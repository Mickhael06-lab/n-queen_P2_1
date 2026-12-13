#include "nqueens.h"
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr uint16_t NONE16 = 0xFFFFu;

struct GlobalCell {
    uint8_t r;
    uint8_t c;
    uint16_t rSeg;
    uint16_t cSeg;
    uint16_t d1Seg;
    uint16_t d2Seg;
};

struct FlatCompResult {
    int maxQ;
    std::vector<uint16_t> flatCoords;
};

struct SegScratch {
    std::vector<uint16_t> rMap, cMap, d1Map, d2Map;
    SegScratch(int nr, int nc, int nd1, int nd2)
        : rMap(nr, NONE16), cMap(nc, NONE16), d1Map(nd1, NONE16), d2Map(nd2, NONE16) {}
};

struct EmitContext {
    const std::vector<std::pair<int, int>>* fixedCoords = nullptr;
    const std::vector<FlatCompResult>* prevParts = nullptr;
    std::vector<std::pair<int, int>>* curBoard = nullptr;
    std::vector<std::vector<std::pair<int, int>>>* out = nullptr;
    size_t totalQueens = 0;

    void emit(const uint16_t* packedCoords, const uint16_t* cur, int maxQ) const {
        if (!prevParts || prevParts->empty()) {
            out->emplace_back();
            auto& b = out->back();
            b.reserve(totalQueens);
            for (const auto& p : *fixedCoords) b.push_back(p);
            for (int i = 0; i < maxQ; ++i) {
                const uint16_t pc = packedCoords[cur[i]];
                b.emplace_back(static_cast<int>(pc >> 8), static_cast<int>(pc & 0xFFu));
            }
            return;
        }
        auto& cb = *curBoard;
        const size_t baseSz = cb.size();
        for (int i = 0; i < maxQ; ++i) {
            const uint16_t pc = packedCoords[cur[i]];
            cb.emplace_back(static_cast<int>(pc >> 8), static_cast<int>(pc & 0xFFu));
        }
        const int numParts = static_cast<int>(prevParts->size());
        auto expand = [&](auto& self, int idx) -> void {
            if (idx == numParts) {
                out->push_back(cb);
                return;
            }
            const auto& part = (*prevParts)[idx];
            const size_t step = static_cast<size_t>(part.maxQ);
            const size_t nC = part.flatCoords.size();
            for (size_t off = 0; off < nC; off += step) {
                for (size_t j = 0; j < step; ++j) {
                    const uint16_t pc = part.flatCoords[off + j];
                    cb.emplace_back(static_cast<int>(pc >> 8), static_cast<int>(pc & 0xFFu));
                }
                self(self, idx + 1);
                cb.resize(cb.size() - step);
            }
        };
        expand(expand, 0);
        cb.resize(baseSz);
    }
};

std::vector<std::vector<std::pair<int, int>>> solveNoWall(int n) {
    const uint32_t full = (n == 32) ? ~0u : ((1u << n) - 1u);
    const int half = n >> 1;
    uint8_t cols[32];
    size_t halfCount = 0;

    auto countDfs = [&](auto& self, int r, uint32_t col, uint32_t d1, uint32_t d2) -> void {
        if (r == n) {
            ++halfCount;
            return;
        }
        uint32_t avail = full & ~(col | d1 | d2);
        while (avail) {
            const uint32_t b = avail & -avail;
            avail ^= b;
            self(self, r + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1);
        }
    };

    for (int c0 = 0; c0 < half; ++c0) {
        const uint32_t b0 = 1u << c0;
        countDfs(countDfs, 1, b0, b0 << 1, b0 >> 1);
    }
    if (n & 1) {
        const uint32_t b0 = 1u << half;
        uint32_t avail1 = (full & ~(b0 | (b0 << 1) | (b0 >> 1))) & ((1u << half) - 1u);
        while (avail1) {
            const uint32_t b1 = avail1 & -avail1;
            avail1 ^= b1;
            countDfs(countDfs, 2, b0 | b1, ((b0 << 1) | b1) << 1, ((b0 >> 1) | b1) >> 1);
        }
    }

    std::vector<std::vector<std::pair<int, int>>> out;
    out.reserve(halfCount * 2);

    auto emitDfs = [&](auto& self, int r, uint32_t col, uint32_t d1, uint32_t d2) -> void {
        if (r == n) {
            out.emplace_back();
            auto& b1 = out.back();
            b1.reserve(static_cast<size_t>(n));
            for (int i = 0; i < n; ++i) b1.emplace_back(i, static_cast<int>(cols[i]));

            out.emplace_back();
            auto& b2 = out.back();
            b2.reserve(static_cast<size_t>(n));
            for (int i = 0; i < n; ++i) b2.emplace_back(i, n - 1 - static_cast<int>(cols[i]));
            return;
        }
        uint32_t avail = full & ~(col | d1 | d2);
        while (avail) {
            const uint32_t b = avail & -avail;
            avail ^= b;
            cols[r] = static_cast<uint8_t>(__builtin_ctz(b));
            self(self, r + 1, col | b, (d1 | b) << 1, (d2 | b) >> 1);
        }
    };

    for (int c0 = 0; c0 < half; ++c0) {
        const uint32_t b0 = 1u << c0;
        cols[0] = static_cast<uint8_t>(c0);
        emitDfs(emitDfs, 1, b0, b0 << 1, b0 >> 1);
    }
    if (n & 1) {
        const uint32_t b0 = 1u << half;
        cols[0] = static_cast<uint8_t>(half);
        uint32_t avail1 = (full & ~(b0 | (b0 << 1) | (b0 >> 1))) & ((1u << half) - 1u);
        while (avail1) {
            const uint32_t b1 = avail1 & -avail1;
            avail1 ^= b1;
            cols[1] = static_cast<uint8_t>(__builtin_ctz(b1));
            emitDfs(emitDfs, 2, b0 | b1, ((b0 << 1) | b1) << 1, ((b0 >> 1) | b1) >> 1);
        }
    }
    return out;
}

class SolverBase {
public:
    int maxQ() const { return maxQ_; }

    size_t countExact() {
        mode_ = Mode::COUNT;
        solCount_ = 0;
        runEnumRoot();
        return solCount_;
    }

    void emitDirect(const EmitContext& ctx) {
        mode_ = Mode::DIRECT;
        ctx_ = &ctx;
        runEnumRoot();
    }

    FlatCompResult solveFlat() {
        prepareExactMaxQ();
        const size_t cnt = countExact();
        flatOut_.clear();
        flatOut_.reserve(cnt * static_cast<size_t>(maxQ_));
        mode_ = Mode::FLAT;
        runEnumRoot();
        return {maxQ_, std::move(flatOut_)};
    }

    virtual void prepareExactMaxQ() = 0;
    virtual ~SolverBase() = default;

protected:
    enum class Mode : uint8_t { COUNT, DIRECT, FLAT };

    int v_ = 0, numR_ = 0, numC_ = 0, numD1_ = 0, numD2_ = 0, maxQ_ = 0, globalUb_ = 0;
    int rowOff_ = 0, colOff_ = 0, d1Off_ = 0, d2Off_ = 0;
    Mode mode_ = Mode::COUNT;
    size_t solCount_ = 0;
    const EmitContext* ctx_ = nullptr;

    std::vector<uint64_t> masks_;
    std::vector<uint16_t> packedCoords_, cellR_, cellC_, cellD1_, cellD2_;
    std::vector<uint16_t> tmpIdx_, tmpSz_, cur_;
    std::vector<uint32_t> tmpPacked_;
    std::vector<uint16_t> flatOut_;

    virtual void runEnumRoot() = 0;

    inline void recordExact() {
        if (mode_ == Mode::COUNT) {
            ++solCount_;
        } else if (mode_ == Mode::DIRECT) {
            ctx_->emit(packedCoords_.data(), cur_.data(), maxQ_);
        } else {
            for (int i = 0; i < maxQ_; ++i) flatOut_.push_back(packedCoords_[cur_[i]]);
        }
    }
};

template <int W>
class SmallSolver final : public SolverBase {
public:
    struct Bits {
        uint64_t w[W]{};
        inline bool any() const {
            uint64_t acc = 0;
            for (int i = 0; i < W; ++i) acc |= w[i];
            return acc != 0;
        }
        inline bool none() const { return !any(); }
        inline void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
        inline void clear(int b) { w[b >> 6] &= ~(1ULL << (b & 63)); }
        inline int popcount() const {
            int c = 0;
            for (int i = 0; i < W; ++i) c += __builtin_popcountll(w[i]);
            return c;
        }
        inline int firstBit() const {
            for (int i = 0; i < W; ++i) {
                if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
            }
            return -1;
        }
        inline Bits andPtr(const uint64_t* p) const {
            Bits r;
            for (int i = 0; i < W; ++i) r.w[i] = w[i] & p[i];
            return r;
        }
        inline void orPtr(const uint64_t* p) {
            for (int i = 0; i < W; ++i) w[i] |= p[i];
        }
        inline Bits operator&(const Bits& o) const {
            Bits r;
            for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i];
            return r;
        }
    };

    struct ActiveSegs {
        Bits r, c, d1, d2;
        inline void clear(int ri, int ci, int d1i, int d2i) {
            r.clear(ri); c.clear(ci); d1.clear(d1i); d2.clear(d2i);
        }
    };

    SmallSolver(const std::vector<GlobalCell>& all, const std::vector<int>& ids, SegScratch& scratch) {
        v_ = static_cast<int>(ids.size());
        packedCoords_.resize(v_);
        cellR_.resize(v_); cellC_.resize(v_); cellD1_.resize(v_); cellD2_.resize(v_);

        for (int i = 0; i < v_; ++i) {
            const GlobalCell& gc = all[ids[i]];
            packedCoords_[i] = static_cast<uint16_t>((static_cast<uint16_t>(gc.r) << 8) | gc.c);
            initAvail_.set(i);

            auto reg = [&](uint16_t seg, int& cnt, std::vector<uint16_t>& mp, Bits& act) -> uint16_t {
                uint16_t idx = mp[seg];
                if (idx == NONE16) {
                    idx = static_cast<uint16_t>(cnt++);
                    mp[seg] = idx;
                    act.set(idx);
                }
                return idx;
            };
            cellR_[i] = reg(gc.rSeg, numR_, scratch.rMap, initAct_.r);
            cellC_[i] = reg(gc.cSeg, numC_, scratch.cMap, initAct_.c);
            cellD1_[i] = reg(gc.d1Seg, numD1_, scratch.d1Map, initAct_.d1);
            cellD2_[i] = reg(gc.d2Seg, numD2_, scratch.d2Map, initAct_.d2);
        }

        for (int i = 0; i < v_; ++i) {
            const GlobalCell& gc = all[ids[i]];
            scratch.rMap[gc.rSeg] = NONE16;
            scratch.cMap[gc.cSeg] = NONE16;
            scratch.d1Map[gc.d1Seg] = NONE16;
            scratch.d2Map[gc.d2Seg] = NONE16;
        }

        wR_ = (numR_ + 63) >> 6; wC_ = (numC_ + 63) >> 6;
        wD1_ = (numD1_ + 63) >> 6; wD2_ = (numD2_ + 63) >> 6;
        rowOff_ = 0;
        colOff_ = numR_ * W;
        d1Off_ = colOff_ + numC_ * W;
        d2Off_ = d1Off_ + numD1_ * W;
        masks_.assign(static_cast<size_t>(d2Off_ + numD2_ * W), 0ULL);

        for (int i = 0; i < v_; ++i) {
            const int wi = i >> 6;
            const uint64_t bi = 1ULL << (i & 63);
            masks_[rowOff_ + cellR_[i] * W + wi] |= bi;
            masks_[colOff_ + cellC_[i] * W + wi] |= bi;
            masks_[d1Off_ + cellD1_[i] * W + wi] |= bi;
            masks_[d2Off_ + cellD2_[i] * W + wi] |= bi;
        }

        const int maxAxis = std::max({numR_, numC_, numD1_, numD2_});
        tmpIdx_.resize(maxAxis);
        tmpSz_.resize(maxAxis);
        tmpPacked_.resize(maxAxis);
        cur_.resize(std::min({v_, numR_, numC_, numD1_, numD2_}));
    }

    void prepareExactMaxQ() override {
        globalUb_ = std::min({v_, numR_, numC_, numD1_, numD2_, greedyCliqueCount(initAvail_)});
        warmStart();
        if (maxQ_ < globalUb_) findMaxQ(initAvail_, 0, initAct_);
    }

protected:
    void runEnumRoot() override { dfsEnum(initAvail_, 0, initAct_); }

private:
    int wR_ = 0, wC_ = 0, wD1_ = 0, wD2_ = 0;
    Bits initAvail_;
    ActiveSegs initAct_;

    inline const uint64_t* segPtr(int off, int idx) const { return masks_.data() + off + idx * W; }

    inline Bits atkMask(int u) const {
        const uint64_t* rm = segPtr(rowOff_, cellR_[u]);
        const uint64_t* cm = segPtr(colOff_, cellC_[u]);
        const uint64_t* d1m = segPtr(d1Off_, cellD1_[u]);
        const uint64_t* d2m = segPtr(d2Off_, cellD2_[u]);
        Bits r;
        for (int i = 0; i < W; ++i) r.w[i] = rm[i] | cm[i] | d1m[i] | d2m[i];
        return r;
    }

    inline Bits andNotAttack(const Bits& m, int u) const {
        const Bits a = atkMask(u);
        Bits r;
        for (int i = 0; i < W; ++i) r.w[i] = m.w[i] & ~a.w[i];
        return r;
    }

    inline Bits andAttack(const Bits& m, int u) const {
        const Bits a = atkMask(u);
        Bits r;
        for (int i = 0; i < W; ++i) r.w[i] = m.w[i] & a.w[i];
        return r;
    }

    inline int attackPopcount(const Bits& m, int u) const { return andAttack(m, u).popcount(); }

    inline bool hasOtherAttack(const Bits& m, int u) const {
        Bits a = andAttack(m, u);
        a.clear(u);
        return a.any();
    }

    inline bool isSimplicial(const Bits& avail, int u) const {
        Bits nb = andAttack(avail, u);
        nb.clear(u);
        const int d = nb.popcount();
        if (d <= 1) return true;
        if (d == 2) {
            const int a = nb.firstBit();
            nb.clear(a);
            const int b = nb.firstBit();
            return cellR_[a] == cellR_[b] || cellC_[a] == cellC_[b] ||
                   cellD1_[a] == cellD1_[b] || cellD2_[a] == cellD2_[b];
        }
        return false;
    }

    int greedyCliqueCount(Bits rem) const {
        int cnt = 0;
        while (rem.any()) {
            const int v = rem.firstBit();
            rem.clear(v);
            Bits cand = andAttack(rem, v);
            while (cand.any()) {
                const int u = cand.firstBit();
                rem.clear(u); cand.clear(u);
                cand = andAttack(cand, u);
            }
            ++cnt;
        }
        return cnt;
    }

    void warmStart() {
        Bits avail = initAvail_;
        int k = 0;
        while (avail.any()) {
            int pick = -1, bestDeg = v_ + 2;
            for (int wi = 0; wi < W; ++wi) {
                uint64_t m = avail.w[wi];
                const int base = wi << 6;
                while (m) {
                    const int cid = base + __builtin_ctzll(m);
                    const int deg = attackPopcount(avail, cid);
                    if (deg < bestDeg) {
                        bestDeg = deg; pick = cid;
                        if (deg == 1) break;
                    }
                    m &= m - 1;
                }
                if (bestDeg == 1) break;
            }
            if (pick == -1) break;
            cur_[k++] = static_cast<uint16_t>(pick);
            avail = andNotAttack(avail, pick);
        }

        bool improved = true;
        while (improved) {
            improved = false;
            for (int i = 0; i < k && !improved; ++i) {
                Bits rem = initAvail_;
                for (int j = 0; j < k; ++j) {
                    if (i != j) rem = andNotAttack(rem, cur_[j]);
                }
                Bits scan = rem;
                while (scan.any()) {
                    const int ca = scan.firstBit();
                    scan.clear(ca);
                    Bits partners = andNotAttack(scan, ca);
                    if (partners.any()) {
                        cur_[i] = static_cast<uint16_t>(ca);
                        cur_[k++] = static_cast<uint16_t>(partners.firstBit());
                        improved = true;
                        break;
                    }
                }
            }
        }
        maxQ_ = k;
    }

    int scanAndEvalAxis(
        const Bits& avail, int need, Bits& actMask, int axisWords, int segOff,
        bool checkSingle, bool allowSimplicial,
        int& minSlack, int& bestBranchSz, Bits& bestBranchMask) {
        int freeCnt = 0, min1 = v_ + 2, min2 = v_ + 2, minIdx1 = -1, minIdx2 = -1;

        for (int wi = 0; wi < axisWords; ++wi) {
            uint64_t m = actMask.w[wi];
            const int base = wi << 6;
            while (m) {
                const int i = base + __builtin_ctzll(m);
                m &= m - 1;
                const Bits inter = avail.andPtr(segPtr(segOff, i));
                const int c = inter.popcount();
                if (c == 0) {
                    actMask.clear(i);
                } else {
                    if (checkSingle && c == 1) {
                        const int u = inter.firstBit();
                        if (allowSimplicial ? isSimplicial(avail, u) : !hasOtherAttack(avail, u)) {
                            return u;
                        }
                    }
                    tmpIdx_[freeCnt] = static_cast<uint16_t>(i);
                    tmpSz_[freeCnt] = static_cast<uint16_t>(c);
                    ++freeCnt;
                    if (c < min1) { min2 = min1; minIdx2 = minIdx1; min1 = c; minIdx1 = i; }
                    else if (c < min2) { min2 = c; minIdx2 = i; }
                }
            }
        }

        if (freeCnt < need) return -1;
        const int slack = freeCnt - need;
        if (slack < minSlack) minSlack = slack;

        if (slack == 0) {
            const Bits m1 = avail.andPtr(segPtr(segOff, minIdx1));
            if (min1 == 1) return m1.firstBit();
            if (min1 < bestBranchSz) { bestBranchSz = min1; bestBranchMask = m1; }
            return -2;
        }

        if (min1 < bestBranchSz && min1 <= 4) {
            const Bits clq = avail.andPtr(segPtr(segOff, minIdx1));
            Bits outside;
            for (int k = 0; k < W; ++k) outside.w[k] = avail.w[k] & ~clq.w[k];
            for (int wi = 0; wi < W; ++wi) {
                uint64_t m = clq.w[wi];
                const int base = wi << 6;
                while (m) {
                    const int u = base + __builtin_ctzll(m);
                    if (andAttack(outside, u).none()) {
                        bestBranchSz = min1; bestBranchMask = clq;
                        return -2;
                    }
                    m &= m - 1;
                }
            }
        }

        if (slack == 1 && min1 + min2 < bestBranchSz) {
            Bits bm = avail.andPtr(segPtr(segOff, minIdx1));
            bm.orPtr(segPtr(segOff, minIdx2));
            bestBranchSz = min1 + min2;
            bestBranchMask = avail & bm;
            return -2;
        }

        const int k = slack + 1;
        if (k > freeCnt || min1 + (k - 1) * min2 >= bestBranchSz) return -2;

        for (int i = 0; i < freeCnt; ++i) {
            tmpPacked_[i] = (static_cast<uint32_t>(tmpSz_[i]) << 16) | tmpIdx_[i];
        }
        std::nth_element(tmpPacked_.begin(), tmpPacked_.begin() + k, tmpPacked_.begin() + freeCnt);

        int sum = 0;
        for (int i = 0; i < k; ++i) sum += static_cast<int>(tmpPacked_[i] >> 16);
        if (sum < bestBranchSz) {
            Bits bm{};
            for (int i = 0; i < k; ++i) bm.orPtr(segPtr(segOff, tmpPacked_[i] & 0xFFFFu));
            bestBranchSz = sum;
            bestBranchMask = avail & bm;
        }
        return -2;
    }

    int greedyCliquePrune(const Bits& avail, int need, int& bestBranchSz, Bits& bestBranchMask) const {
        Bits rem = avail, minClq{};
        int minClqSz = v_ + 2, gcCnt = 0;
        while (rem.any() && gcCnt < need) {
            const int v = rem.firstBit();
            rem.clear(v);
            Bits clq{}; clq.set(v);
            Bits cand = andAttack(rem, v);
            int sz = 1;
            while (cand.any()) {
                const int u = cand.firstBit();
                rem.clear(u); cand.clear(u); clq.set(u); ++sz;
                cand = andAttack(cand, u);
            }
            if (sz < minClqSz) { minClqSz = sz; minClq = clq; }
            ++gcCnt;
        }
        if (rem.none()) {
            if (gcCnt < need) return -1;
            if (minClqSz == 1) return minClq.firstBit();
            if (minClqSz < bestBranchSz) { bestBranchSz = minClqSz; bestBranchMask = minClq; }
        }
        return -2;
    }

    void findMaxQ(Bits avail, int placed, ActiveSegs act) {
        while (true) {
            if (maxQ_ == globalUb_) return;
            if (placed > maxQ_ && (maxQ_ = placed) == globalUb_) return;
            const int remCells = avail.popcount();
            if (remCells == 0) return;
            if (placed + 1 > maxQ_ && (maxQ_ = placed + 1) == globalUb_) return;

            const int need = maxQ_ - placed + 1;
            if (remCells < need) return;

            auto applyPick = [&](int u) {
                ++placed;
                avail = andNotAttack(avail, u);
                act.clear(cellR_[u], cellC_[u], cellD1_[u], cellD2_[u]);
            };

            int minSlack = v_ + 2, bestBranchSz = remCells + 1;
            Bits bestBranchMask{};
            int st = scanAndEvalAxis(avail, need, act.r, wR_, rowOff_, true, true, minSlack, bestBranchSz, bestBranchMask);
            if (st == -1) return;
            if (st >= 0) { applyPick(st); continue; }
            st = scanAndEvalAxis(avail, need, act.c, wC_, colOff_, false, false, minSlack, bestBranchSz, bestBranchMask);
            if (st == -1) return;
            if (st >= 0) { applyPick(st); continue; }
            st = scanAndEvalAxis(avail, need, act.d1, wD1_, d1Off_, false, false, minSlack, bestBranchSz, bestBranchMask);
            if (st == -1) return;
            if (st >= 0) { applyPick(st); continue; }
            st = scanAndEvalAxis(avail, need, act.d2, wD2_, d2Off_, false, false, minSlack, bestBranchSz, bestBranchMask);
            if (st == -1) return;
            if (st >= 0) { applyPick(st); continue; }

            if (minSlack >= 1 && bestBranchSz > 2) {
                st = greedyCliquePrune(avail, need, bestBranchSz, bestBranchMask);
                if (st == -1) return;
                if (st >= 0) { applyPick(st); continue; }
            }

            int remLeft = remCells;
            Bits curAvail = avail;
            for (int wi = 0; wi < W; ++wi) {
                uint64_t m = bestBranchMask.w[wi];
                const int base = wi << 6;
                while (m) {
                    const int cid = base + __builtin_ctzll(m);
                    m &= m - 1;
                    curAvail.clear(cid);
                    --remLeft;
                    ActiveSegs nextAct = act;
                    nextAct.clear(cellR_[cid], cellC_[cid], cellD1_[cid], cellD2_[cid]);
                    findMaxQ(andNotAttack(curAvail, cid), placed + 1, nextAct);
                    if (maxQ_ == globalUb_ || placed + remLeft <= maxQ_) return;
                }
            }
            return;
        }
    }

    void dfsEnum(Bits avail, int placed, ActiveSegs act) {
        while (true) {
            const int need = maxQ_ - placed;
            if (need == 0) { recordExact(); return; }
            if (need == 1) {
                if (mode_ == Mode::COUNT) { solCount_ += static_cast<size_t>(avail.popcount()); return; }
                for (int wi = 0; wi < W; ++wi) {
                    uint64_t m = avail.w[wi];
                    const int base = wi << 6;
                    while (m) {
                        cur_[placed] = static_cast<uint16_t>(base + __builtin_ctzll(m));
                        recordExact();
                        m &= m - 1;
                    }
                }
                return;
            }
            if (need == 2) {
                Bits rem = avail;
                for (int wi = 0; wi < W; ++wi) {
                    uint64_t m = rem.w[wi];
                    const int base = wi << 6;
                    while (m) {
                        const int u = base + __builtin_ctzll(m);
                        m &= m - 1;
                        rem.w[wi] = m;
                        const Bits atk = atkMask(u);
                        if (mode_ == Mode::COUNT) {
                            for (int pw = wi; pw < W; ++pw) {
                                solCount_ += static_cast<size_t>(__builtin_popcountll(rem.w[pw] & ~atk.w[pw]));
                            }
                        } else {
                            cur_[placed] = static_cast<uint16_t>(u);
                            for (int pw = wi; pw < W; ++pw) {
                                uint64_t pm = rem.w[pw] & ~atk.w[pw];
                                const int pbase = pw << 6;
                                while (pm) {
                                    cur_[placed + 1] = static_cast<uint16_t>(pbase + __builtin_ctzll(pm));
                                    recordExact();
                                    pm &= pm - 1;
                                }
                            }
                        }
                    }
                }
                return;
            }

            const int remCells = avail.popcount();
            if (remCells < need) return;
            if (remCells == need) {
                int p = placed;
                for (int wi = 0; wi < W; ++wi) {
                    uint64_t m = avail.w[wi];
                    const int base = wi << 6;
                    while (m) {
                        const int u = base + __builtin_ctzll(m);
                        if (hasOtherAttack(avail, u)) return;
                        cur_[p++] = static_cast<uint16_t>(u);
                        m &= m - 1;
                    }
                }
                recordExact();
                return;
            }

            auto takeForced = [&](int u) {
                cur_[placed++] = static_cast<uint16_t>(u);
                avail = andNotAttack(avail, u);
                act.clear(cellR_[u], cellC_[u], cellD1_[u], cellD2_[u]);
            };

            int minSlack = v_ + 2, bestBranchSz = remCells + 1;
            Bits bestBranchMask{};
            int st = scanAndEvalAxis(avail, need, act.r, wR_, rowOff_, true, false, minSlack, bestBranchSz, bestBranchMask);
            if (st == -1) return;
            if (st >= 0) { takeForced(st); continue; }
            st = scanAndEvalAxis(avail, need, act.c, wC_, colOff_, false, false, minSlack, bestBranchSz, bestBranchMask);
            if (st == -1) return;
            if (st >= 0) { takeForced(st); continue; }
            st = scanAndEvalAxis(avail, need, act.d1, wD1_, d1Off_, false, false, minSlack, bestBranchSz, bestBranchMask);
            if (st == -1) return;
            if (st >= 0) { takeForced(st); continue; }
            st = scanAndEvalAxis(avail, need, act.d2, wD2_, d2Off_, false, false, minSlack, bestBranchSz, bestBranchMask);
            if (st == -1) return;
            if (st >= 0) { takeForced(st); continue; }

            if (minSlack >= 1 && bestBranchSz > 2) {
                st = greedyCliquePrune(avail, need, bestBranchSz, bestBranchMask);
                if (st == -1) return;
                if (st >= 0) { takeForced(st); continue; }
            }

            int remLeft = remCells;
            Bits curAvail = avail;
            for (int wi = 0; wi < W; ++wi) {
                uint64_t m = bestBranchMask.w[wi];
                const int base = wi << 6;
                while (m) {
                    const int cid = base + __builtin_ctzll(m);
                    m &= m - 1;
                    cur_[placed] = static_cast<uint16_t>(cid);
                    curAvail.clear(cid);
                    --remLeft;
                    ActiveSegs nextAct = act;
                    nextAct.clear(cellR_[cid], cellC_[cid], cellD1_[cid], cellD2_[cid]);
                    dfsEnum(andNotAttack(curAvail, cid), placed + 1, nextAct);
                    if (remLeft < need) return;
                }
            }
            return;
        }
    }
};

class DynamicSolver final : public SolverBase {
public:
    DynamicSolver(const std::vector<GlobalCell>& all, const std::vector<int>& ids, SegScratch& scratch) {
        v_ = static_cast<int>(ids.size());
        W_ = (v_ + 63) >> 6;
        packedCoords_.resize(v_);
        cellR_.resize(v_); cellC_.resize(v_); cellD1_.resize(v_); cellD2_.resize(v_);

        for (int i = 0; i < v_; ++i) {
            const GlobalCell& gc = all[ids[i]];
            packedCoords_[i] = static_cast<uint16_t>((static_cast<uint16_t>(gc.r) << 8) | gc.c);
            auto reg = [&](uint16_t seg, int& cnt, std::vector<uint16_t>& mp) -> uint16_t {
                uint16_t idx = mp[seg];
                if (idx == NONE16) { idx = static_cast<uint16_t>(cnt++); mp[seg] = idx; }
                return idx;
            };
            cellR_[i] = reg(gc.rSeg, numR_, scratch.rMap);
            cellC_[i] = reg(gc.cSeg, numC_, scratch.cMap);
            cellD1_[i] = reg(gc.d1Seg, numD1_, scratch.d1Map);
            cellD2_[i] = reg(gc.d2Seg, numD2_, scratch.d2Map);
        }

        for (int i = 0; i < v_; ++i) {
            const GlobalCell& gc = all[ids[i]];
            scratch.rMap[gc.rSeg] = NONE16;
            scratch.cMap[gc.cSeg] = NONE16;
            scratch.d1Map[gc.d1Seg] = NONE16;
            scratch.d2Map[gc.d2Seg] = NONE16;
        }

        wR_ = (numR_ + 63) >> 6; wC_ = (numC_ + 63) >> 6;
        wD1_ = (numD1_ + 63) >> 6; wD2_ = (numD2_ + 63) >> 6;
        frameWords_ = 2 * W_ + wR_ + wC_ + wD1_ + wD2_;

        rowOff_ = 0;
        colOff_ = numR_ * W_;
        d1Off_ = colOff_ + numC_ * W_;
        d2Off_ = d1Off_ + numD1_ * W_;
        masks_.assign(static_cast<size_t>(d2Off_ + numD2_ * W_), 0ULL);

        for (int i = 0; i < v_; ++i) {
            const int wi = i >> 6;
            const uint64_t bi = 1ULL << (i & 63);
            masks_[rowOff_ + cellR_[i] * W_ + wi] |= bi;
            masks_[colOff_ + cellC_[i] * W_ + wi] |= bi;
            masks_[d1Off_ + cellD1_[i] * W_ + wi] |= bi;
            masks_[d2Off_ + cellD2_[i] * W_ + wi] |= bi;
        }

        const int maxAxis = std::max({numR_, numC_, numD1_, numD2_});
        tmpIdx_.resize(maxAxis);
        tmpSz_.resize(maxAxis);
        tmpPacked_.resize(maxAxis);
        cur_.resize(std::min({v_, numR_, numC_, numD1_, numD2_}));
        scratchW_.assign(static_cast<size_t>(5 * W_), 0ULL);
    }

    void prepareExactMaxQ() override {
        globalUb_ = std::min({v_, numR_, numC_, numD1_, numD2_, greedyCliqueInit()});
        arena_.assign(static_cast<size_t>(globalUb_ + 2) * static_cast<size_t>(frameWords_), 0ULL);
        warmStart();
        if (maxQ_ < globalUb_) {
            initRootFrame();
            findMaxQ(0, 0);
        }
    }

protected:
    void runEnumRoot() override {
        initRootFrame();
        dfsEnum(0, 0);
    }

private:
    int W_ = 0, wR_ = 0, wC_ = 0, wD1_ = 0, wD2_ = 0, frameWords_ = 0;
    std::vector<uint64_t> arena_, scratchW_;

    inline uint64_t* availAt(int d) { return arena_.data() + d * frameWords_; }
    inline uint64_t* branchAt(int d) { return arena_.data() + d * frameWords_ + W_; }
    inline uint64_t* actRAt(int d) { return arena_.data() + d * frameWords_ + 2 * W_; }
    inline uint64_t* actCAt(int d) { return actRAt(d) + wR_; }
    inline uint64_t* actD1At(int d) { return actCAt(d) + wC_; }
    inline uint64_t* actD2At(int d) { return actD1At(d) + wD1_; }
    inline const uint64_t* segPtr(int off, int idx) const { return masks_.data() + off + idx * W_; }

    static inline void fillBits(uint64_t* p, int nBits, int nWords) {
        std::memset(p, 0, static_cast<size_t>(nWords) * sizeof(uint64_t));
        const int full = nBits >> 6;
        for (int i = 0; i < full; ++i) p[i] = ~0ULL;
        if (nBits & 63) p[full] = (1ULL << (nBits & 63)) - 1ULL;
    }

    static inline int popcountN(const uint64_t* p, int nWords) {
        int c = 0;
        for (int i = 0; i < nWords; ++i) c += __builtin_popcountll(p[i]);
        return c;
    }

    static inline int firstBitN(const uint64_t* p, int nWords) {
        for (int i = 0; i < nWords; ++i) {
            if (p[i]) return (i << 6) + __builtin_ctzll(p[i]);
        }
        return -1;
    }

    static inline bool anyN(const uint64_t* p, int nWords) {
        uint64_t acc = 0;
        for (int i = 0; i < nWords; ++i) acc |= p[i];
        return acc != 0;
    }

    static inline void clearBit(uint64_t* p, int b) { p[b >> 6] &= ~(1ULL << (b & 63)); }
    static inline void setBit(uint64_t* p, int b) { p[b >> 6] |= (1ULL << (b & 63)); }

    void initRootFrame() {
        fillBits(availAt(0), v_, W_);
        fillBits(actRAt(0), numR_, wR_);
        fillBits(actCAt(0), numC_, wC_);
        fillBits(actD1At(0), numD1_, wD1_);
        fillBits(actD2At(0), numD2_, wD2_);
    }

    inline void andNotAttackTo(uint64_t* dst, const uint64_t* src, int u) const {
        const uint64_t* rm = segPtr(rowOff_, cellR_[u]);
        const uint64_t* cm = segPtr(colOff_, cellC_[u]);
        const uint64_t* d1m = segPtr(d1Off_, cellD1_[u]);
        const uint64_t* d2m = segPtr(d2Off_, cellD2_[u]);
        for (int i = 0; i < W_; ++i) dst[i] = src[i] & ~(rm[i] | cm[i] | d1m[i] | d2m[i]);
    }

    inline void andAttackTo(uint64_t* dst, const uint64_t* src, int u) const {
        const uint64_t* rm = segPtr(rowOff_, cellR_[u]);
        const uint64_t* cm = segPtr(colOff_, cellC_[u]);
        const uint64_t* d1m = segPtr(d1Off_, cellD1_[u]);
        const uint64_t* d2m = segPtr(d2Off_, cellD2_[u]);
        for (int i = 0; i < W_; ++i) dst[i] = src[i] & (rm[i] | cm[i] | d1m[i] | d2m[i]);
    }

    inline int attackPopcount(const uint64_t* src, int u) const {
        const uint64_t* rm = segPtr(rowOff_, cellR_[u]);
        const uint64_t* cm = segPtr(colOff_, cellC_[u]);
        const uint64_t* d1m = segPtr(d1Off_, cellD1_[u]);
        const uint64_t* d2m = segPtr(d2Off_, cellD2_[u]);
        int c = 0;
        for (int i = 0; i < W_; ++i) c += __builtin_popcountll(src[i] & (rm[i] | cm[i] | d1m[i] | d2m[i]));
        return c;
    }

    inline bool hasOtherAttack(const uint64_t* src, int u) const {
        const uint64_t* rm = segPtr(rowOff_, cellR_[u]);
        const uint64_t* cm = segPtr(colOff_, cellC_[u]);
        const uint64_t* d1m = segPtr(d1Off_, cellD1_[u]);
        const uint64_t* d2m = segPtr(d2Off_, cellD2_[u]);
        const int uw = u >> 6;
        const uint64_t ub = 1ULL << (u & 63);
        for (int i = 0; i < W_; ++i) {
            uint64_t hit = src[i] & (rm[i] | cm[i] | d1m[i] | d2m[i]);
            if (i == uw) hit &= ~ub;
            if (hit) return true;
        }
        return false;
    }

    inline bool isSimplicial(const uint64_t* avail, int u) {
        uint64_t* nb = scratchW_.data();
        andAttackTo(nb, avail, u);
        clearBit(nb, u);
        const int d = popcountN(nb, W_);
        if (d <= 1) return true;
        if (d == 2) {
            const int a = firstBitN(nb, W_);
            clearBit(nb, a);
            const int b = firstBitN(nb, W_);
            return cellR_[a] == cellR_[b] || cellC_[a] == cellC_[b] ||
                   cellD1_[a] == cellD1_[b] || cellD2_[a] == cellD2_[b];
        }
        return false;
    }

    int greedyCliqueInit() {
        uint64_t* rem = scratchW_.data();
        uint64_t* cand = rem + W_;
        fillBits(rem, v_, W_);
        int cnt = 0;
        while (true) {
            const int v = firstBitN(rem, W_);
            if (v == -1) break;
            clearBit(rem, v);
            andAttackTo(cand, rem, v);
            while (true) {
                const int u = firstBitN(cand, W_);
                if (u == -1) break;
                clearBit(rem, u); clearBit(cand, u);
                andAttackTo(cand, cand, u);
            }
            ++cnt;
        }
        return cnt;
    }

    void warmStart() {
        uint64_t* avail = scratchW_.data();
        uint64_t* rem = avail + W_;
        uint64_t* scan = rem + W_;
        uint64_t* partners = scan + W_;
        fillBits(avail, v_, W_);
        int k = 0;
        while (anyN(avail, W_)) {
            int pick = -1, bestDeg = v_ + 2;
            for (int wi = 0; wi < W_; ++wi) {
                uint64_t m = avail[wi];
                const int base = wi << 6;
                while (m) {
                    const int cid = base + __builtin_ctzll(m);
                    const int deg = attackPopcount(avail, cid);
                    if (deg < bestDeg) { bestDeg = deg; pick = cid; if (deg == 1) break; }
                    m &= m - 1;
                }
                if (bestDeg == 1) break;
            }
            if (pick == -1) break;
            cur_[k++] = static_cast<uint16_t>(pick);
            andNotAttackTo(avail, avail, pick);
        }

        bool improved = true;
        while (improved) {
            improved = false;
            for (int i = 0; i < k && !improved; ++i) {
                fillBits(rem, v_, W_);
                for (int j = 0; j < k; ++j) if (i != j) andNotAttackTo(rem, rem, cur_[j]);
                std::memcpy(scan, rem, static_cast<size_t>(W_) * sizeof(uint64_t));
                while (true) {
                    const int ca = firstBitN(scan, W_);
                    if (ca == -1) break;
                    clearBit(scan, ca);
                    andNotAttackTo(partners, scan, ca);
                    const int cb = firstBitN(partners, W_);
                    if (cb != -1) {
                        cur_[i] = static_cast<uint16_t>(ca);
                        cur_[k++] = static_cast<uint16_t>(cb);
                        improved = true;
                        break;
                    }
                }
            }
        }
        maxQ_ = k;
    }

    int scanAndEvalAxis(
        const uint64_t* avail, int need, uint64_t* actMask, int axisWords, int segOff,
        bool checkSingle, bool allowSimplicial,
        int& minSlack, int& bestBranchSz, uint64_t* bestBranchMask) {
        int freeCnt = 0, min1 = v_ + 2, min2 = v_ + 2, minIdx1 = -1, minIdx2 = -1;

        for (int wi = 0; wi < axisWords; ++wi) {
            uint64_t m = actMask[wi];
            const int base = wi << 6;
            while (m) {
                const int i = base + __builtin_ctzll(m);
                m &= m - 1;
                const uint64_t* sp = segPtr(segOff, i);
                int c = 0, firstU = -1;
                for (int k = 0; k < W_; ++k) {
                    const uint64_t inter = avail[k] & sp[k];
                    if (inter) {
                        if (firstU == -1) firstU = (k << 6) + __builtin_ctzll(inter);
                        c += __builtin_popcountll(inter);
                    }
                }
                if (c == 0) {
                    clearBit(actMask, i);
                } else {
                    if (checkSingle && c == 1) {
                        if (allowSimplicial ? isSimplicial(avail, firstU) : !hasOtherAttack(avail, firstU)) {
                            return firstU;
                        }
                    }
                    tmpIdx_[freeCnt] = static_cast<uint16_t>(i);
                    tmpSz_[freeCnt] = static_cast<uint16_t>(c);
                    ++freeCnt;
                    if (c < min1) { min2 = min1; minIdx2 = minIdx1; min1 = c; minIdx1 = i; }
                    else if (c < min2) { min2 = c; minIdx2 = i; }
                }
            }
        }

        if (freeCnt < need) return -1;
        const int slack = freeCnt - need;
        if (slack < minSlack) minSlack = slack;

        if (slack == 0) {
            const uint64_t* sp = segPtr(segOff, minIdx1);
            if (min1 == 1) {
                for (int k = 0; k < W_; ++k) {
                    const uint64_t inter = avail[k] & sp[k];
                    if (inter) return (k << 6) + __builtin_ctzll(inter);
                }
            }
            if (min1 < bestBranchSz) {
                bestBranchSz = min1;
                for (int k = 0; k < W_; ++k) bestBranchMask[k] = avail[k] & sp[k];
            }
            return -2;
        }

        if (min1 < bestBranchSz && min1 <= 4) {
            uint64_t* clq = scratchW_.data();
            uint64_t* outside = clq + W_;
            const uint64_t* sp = segPtr(segOff, minIdx1);
            for (int k = 0; k < W_; ++k) { clq[k] = avail[k] & sp[k]; outside[k] = avail[k] & ~clq[k]; }
            for (int wi = 0; wi < W_; ++wi) {
                uint64_t m = clq[wi];
                const int base = wi << 6;
                while (m) {
                    const int u = base + __builtin_ctzll(m);
                    if (attackPopcount(outside, u) == 0) {
                        bestBranchSz = min1;
                        std::memcpy(bestBranchMask, clq, static_cast<size_t>(W_) * sizeof(uint64_t));
                        return -2;
                    }
                    m &= m - 1;
                }
            }
        }

        if (slack == 1 && min1 + min2 < bestBranchSz) {
            const uint64_t* sp1 = segPtr(segOff, minIdx1);
            const uint64_t* sp2 = segPtr(segOff, minIdx2);
            bestBranchSz = min1 + min2;
            for (int k = 0; k < W_; ++k) bestBranchMask[k] = avail[k] & (sp1[k] | sp2[k]);
            return -2;
        }

        const int k = slack + 1;
        if (k > freeCnt || min1 + (k - 1) * min2 >= bestBranchSz) return -2;

        for (int i = 0; i < freeCnt; ++i) {
            tmpPacked_[i] = (static_cast<uint32_t>(tmpSz_[i]) << 16) | tmpIdx_[i];
        }
        std::nth_element(tmpPacked_.begin(), tmpPacked_.begin() + k, tmpPacked_.begin() + freeCnt);

        int sum = 0;
        for (int i = 0; i < k; ++i) sum += static_cast<int>(tmpPacked_[i] >> 16);
        if (sum < bestBranchSz) {
            bestBranchSz = sum;
            std::memset(bestBranchMask, 0, static_cast<size_t>(W_) * sizeof(uint64_t));
            for (int i = 0; i < k; ++i) {
                const uint64_t* sp = segPtr(segOff, tmpPacked_[i] & 0xFFFFu);
                for (int j = 0; j < W_; ++j) bestBranchMask[j] |= sp[j];
            }
            for (int j = 0; j < W_; ++j) bestBranchMask[j] &= avail[j];
        }
        return -2;
    }

    int greedyCliquePrune(const uint64_t* avail, int need, int& bestBranchSz, uint64_t* bestBranchMask) {
        uint64_t* rem = scratchW_.data();
        uint64_t* clq = rem + W_;
        uint64_t* cand = clq + W_;
        uint64_t* minClq = cand + W_;
        std::memcpy(rem, avail, static_cast<size_t>(W_) * sizeof(uint64_t));
        int minClqSz = v_ + 2, gcCnt = 0;

        while (gcCnt < need) {
            const int v = firstBitN(rem, W_);
            if (v == -1) break;
            clearBit(rem, v);
            std::memset(clq, 0, static_cast<size_t>(W_) * sizeof(uint64_t));
            setBit(clq, v);
            andAttackTo(cand, rem, v);
            int sz = 1;
            while (true) {
                const int u = firstBitN(cand, W_);
                if (u == -1) break;
                clearBit(rem, u); clearBit(cand, u); setBit(clq, u); ++sz;
                andAttackTo(cand, cand, u);
            }
            if (sz < minClqSz) {
                minClqSz = sz;
                std::memcpy(minClq, clq, static_cast<size_t>(W_) * sizeof(uint64_t));
            }
            ++gcCnt;
        }
        if (!anyN(rem, W_)) {
            if (gcCnt < need) return -1;
            if (minClqSz == 1) return firstBitN(minClq, W_);
            if (minClqSz < bestBranchSz) {
                bestBranchSz = minClqSz;
                std::memcpy(bestBranchMask, minClq, static_cast<size_t>(W_) * sizeof(uint64_t));
            }
        }
        return -2;
    }

    inline void clearActCell(int d, int u) {
        clearBit(actRAt(d), cellR_[u]); clearBit(actCAt(d), cellC_[u]);
        clearBit(actD1At(d), cellD1_[u]); clearBit(actD2At(d), cellD2_[u]);
    }

    inline void copyAct(int dstD, int srcD) {
        const size_t actWords = static_cast<size_t>(wR_ + wC_ + wD1_ + wD2_);
        std::memcpy(actRAt(dstD), actRAt(srcD), actWords * sizeof(uint64_t));
    }

    void findMaxQ(int d, int placed) {
        uint64_t* avail = availAt(d);
        uint64_t* bmask = branchAt(d);
        while (true) {
            if (maxQ_ == globalUb_) return;
            if (placed > maxQ_ && (maxQ_ = placed) == globalUb_) return;
            const int remCells = popcountN(avail, W_);
            if (remCells == 0) return;
            if (placed + 1 > maxQ_ && (maxQ_ = placed + 1) == globalUb_) return;

            const int need = maxQ_ - placed + 1;
            if (remCells < need) return;

            auto applyPick = [&](int u) {
                ++placed;
                andNotAttackTo(avail, avail, u);
                clearActCell(d, u);
            };

            int minSlack = v_ + 2, bestBranchSz = remCells + 1;
            int st = scanAndEvalAxis(avail, need, actRAt(d), wR_, rowOff_, true, true, minSlack, bestBranchSz, bmask);
            if (st == -1) return;
            if (st >= 0) { applyPick(st); continue; }
            st = scanAndEvalAxis(avail, need, actCAt(d), wC_, colOff_, false, false, minSlack, bestBranchSz, bmask);
            if (st == -1) return;
            if (st >= 0) { applyPick(st); continue; }
            st = scanAndEvalAxis(avail, need, actD1At(d), wD1_, d1Off_, false, false, minSlack, bestBranchSz, bmask);
            if (st == -1) return;
            if (st >= 0) { applyPick(st); continue; }
            st = scanAndEvalAxis(avail, need, actD2At(d), wD2_, d2Off_, false, false, minSlack, bestBranchSz, bmask);
            if (st == -1) return;
            if (st >= 0) { applyPick(st); continue; }

            if (minSlack >= 1 && bestBranchSz > 2) {
                st = greedyCliquePrune(avail, need, bestBranchSz, bmask);
                if (st == -1) return;
                if (st >= 0) { applyPick(st); continue; }
            }

            int remLeft = remCells;
            for (int wi = 0; wi < W_; ++wi) {
                uint64_t m = bmask[wi];
                const int base = wi << 6;
                while (m) {
                    const int cid = base + __builtin_ctzll(m);
                    m &= m - 1;
                    clearBit(avail, cid);
                    --remLeft;
                    andNotAttackTo(availAt(d + 1), avail, cid);
                    copyAct(d + 1, d);
                    clearActCell(d + 1, cid);
                    findMaxQ(d + 1, placed + 1);
                    if (maxQ_ == globalUb_ || placed + remLeft <= maxQ_) return;
                }
            }
            return;
        }
    }

    void dfsEnum(int d, int placed) {
        uint64_t* avail = availAt(d);
        uint64_t* bmask = branchAt(d);
        while (true) {
            const int need = maxQ_ - placed;
            if (need == 0) { recordExact(); return; }
            if (need == 1) {
                if (mode_ == Mode::COUNT) { solCount_ += static_cast<size_t>(popcountN(avail, W_)); return; }
                for (int wi = 0; wi < W_; ++wi) {
                    uint64_t m = avail[wi];
                    const int base = wi << 6;
                    while (m) {
                        cur_[placed] = static_cast<uint16_t>(base + __builtin_ctzll(m));
                        recordExact();
                        m &= m - 1;
                    }
                }
                return;
            }
            if (need == 2) {
                uint64_t* rem = scratchW_.data();
                std::memcpy(rem, avail, static_cast<size_t>(W_) * sizeof(uint64_t));
                for (int wi = 0; wi < W_; ++wi) {
                    uint64_t m = rem[wi];
                    const int base = wi << 6;
                    while (m) {
                        const int u = base + __builtin_ctzll(m);
                        m &= m - 1;
                        rem[wi] = m;
                        const uint64_t* rm = segPtr(rowOff_, cellR_[u]);
                        const uint64_t* cm = segPtr(colOff_, cellC_[u]);
                        const uint64_t* d1m = segPtr(d1Off_, cellD1_[u]);
                        const uint64_t* d2m = segPtr(d2Off_, cellD2_[u]);
                        if (mode_ == Mode::COUNT) {
                            for (int pw = wi; pw < W_; ++pw) {
                                solCount_ += static_cast<size_t>(__builtin_popcountll(rem[pw] & ~(rm[pw] | cm[pw] | d1m[pw] | d2m[pw])));
                            }
                        } else {
                            cur_[placed] = static_cast<uint16_t>(u);
                            for (int pw = wi; pw < W_; ++pw) {
                                uint64_t pm = rem[pw] & ~(rm[pw] | cm[pw] | d1m[pw] | d2m[pw]);
                                const int pbase = pw << 6;
                                while (pm) {
                                    cur_[placed + 1] = static_cast<uint16_t>(pbase + __builtin_ctzll(pm));
                                    recordExact();
                                    pm &= pm - 1;
                                }
                            }
                        }
                    }
                }
                return;
            }

            const int remCells = popcountN(avail, W_);
            if (remCells < need) return;
            if (remCells == need) {
                int p = placed;
                for (int wi = 0; wi < W_; ++wi) {
                    uint64_t m = avail[wi];
                    const int base = wi << 6;
                    while (m) {
                        const int u = base + __builtin_ctzll(m);
                        if (hasOtherAttack(avail, u)) return;
                        cur_[p++] = static_cast<uint16_t>(u);
                        m &= m - 1;
                    }
                }
                recordExact();
                return;
            }

            auto takeForced = [&](int u) {
                cur_[placed++] = static_cast<uint16_t>(u);
                andNotAttackTo(avail, avail, u);
                clearActCell(d, u);
            };

            int minSlack = v_ + 2, bestBranchSz = remCells + 1;
            int st = scanAndEvalAxis(avail, need, actRAt(d), wR_, rowOff_, true, false, minSlack, bestBranchSz, bmask);
            if (st == -1) return;
            if (st >= 0) { takeForced(st); continue; }
            st = scanAndEvalAxis(avail, need, actCAt(d), wC_, colOff_, false, false, minSlack, bestBranchSz, bmask);
            if (st == -1) return;
            if (st >= 0) { takeForced(st); continue; }
            st = scanAndEvalAxis(avail, need, actD1At(d), wD1_, d1Off_, false, false, minSlack, bestBranchSz, bmask);
            if (st == -1) return;
            if (st >= 0) { takeForced(st); continue; }
            st = scanAndEvalAxis(avail, need, actD2At(d), wD2_, d2Off_, false, false, minSlack, bestBranchSz, bmask);
            if (st == -1) return;
            if (st >= 0) { takeForced(st); continue; }

            if (minSlack >= 1 && bestBranchSz > 2) {
                st = greedyCliquePrune(avail, need, bestBranchSz, bmask);
                if (st == -1) return;
                if (st >= 0) { takeForced(st); continue; }
            }

            int remLeft = remCells;
            for (int wi = 0; wi < W_; ++wi) {
                uint64_t m = bmask[wi];
                const int base = wi << 6;
                while (m) {
                    const int cid = base + __builtin_ctzll(m);
                    m &= m - 1;
                    cur_[placed] = static_cast<uint16_t>(cid);
                    clearBit(avail, cid);
                    --remLeft;
                    andNotAttackTo(availAt(d + 1), avail, cid);
                    copyAct(d + 1, d);
                    clearActCell(d + 1, cid);
                    dfsEnum(d + 1, placed + 1);
                    if (remLeft < need) return;
                }
            }
            return;
        }
    }
};

std::unique_ptr<SolverBase> makeSolver(
    const std::vector<GlobalCell>& all, const std::vector<int>& comp, SegScratch& scratch) {
    const int sz = static_cast<int>(comp.size());
    if (sz <= 64) return std::make_unique<SmallSolver<1>>(all, comp, scratch);
    if (sz <= 128) return std::make_unique<SmallSolver<2>>(all, comp, scratch);
    if (sz <= 192) return std::make_unique<SmallSolver<3>>(all, comp, scratch);
    if (sz <= 256) return std::make_unique<SmallSolver<4>>(all, comp, scratch);
    return std::make_unique<DynamicSolver>(all, comp, scratch);
}

std::vector<std::vector<std::pair<int, int>>> runLastAndStream(
    SolverBase& solver,
    const std::vector<std::pair<int, int>>& fixedCoords,
    const std::vector<FlatCompResult>& prevParts) {
    solver.prepareExactMaxQ();
    const size_t lastCnt = solver.countExact();

    size_t prevSols = 1;
    size_t totalQueens = fixedCoords.size() + static_cast<size_t>(solver.maxQ());
    for (const auto& p : prevParts) {
        prevSols *= (p.flatCoords.size() / static_cast<size_t>(p.maxQ));
        totalQueens += static_cast<size_t>(p.maxQ);
    }

    std::vector<std::vector<std::pair<int, int>>> out;
    out.reserve(prevSols * lastCnt);

    std::vector<std::pair<int, int>> curBoard;
    if (!prevParts.empty()) {
        curBoard.reserve(totalQueens);
        for (const auto& p : fixedCoords) curBoard.push_back(p);
    }

    EmitContext ctx{&fixedCoords, &prevParts, &curBoard, &out, totalQueens};
    solver.emitDirect(ctx);
    return out;
}

inline bool isSingleLineClique(const std::vector<GlobalCell>& all, const std::vector<int>& comp) {
    const int sz = static_cast<int>(comp.size());
    if (sz <= 2) return true;
    const GlobalCell& f = all[comp[0]];
    bool sameR = true, sameC = true, sameD1 = true, sameD2 = true;
    for (int i = 1; i < sz; ++i) {
        const GlobalCell& g = all[comp[i]];
        sameR &= (g.rSeg == f.rSeg);
        sameC &= (g.cSeg == f.cSeg);
        sameD1 &= (g.d1Seg == f.d1Seg);
        sameD2 &= (g.d2Seg == f.d2Seg);
        if (!sameR && !sameC && !sameD1 && !sameD2) return false;
    }
    return true;
}

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
    if (n <= 0 || static_cast<int>(grid.size()) < n) return {};

    bool hasWall = false;
    for (int r = 0; r < n && !hasWall; ++r) {
        if (static_cast<int>(grid[r].size()) < n) { hasWall = true; break; }
        for (int c = 0; c < n; ++c) {
            if (grid[r][c] == 'W') { hasWall = true; break; }
        }
    }
    if (!hasWall && n >= 4 && n <= 32) return solveNoWall(n);

    auto wallAt = [&](int r, int c) {
        return c >= static_cast<int>(grid[r].size()) || grid[r][c] == 'W';
    };

    std::vector<GlobalCell> cells;
    std::vector<std::vector<int>> comps;
    int rSegCnt = 0, cSegCnt = 0, d1SegCnt = 0, d2SegCnt = 0;

    {
        std::vector<uint16_t> parent;
        std::vector<uint16_t> curColSeg(n, 0), curD1Seg(2 * n, 0), curD2Seg(2 * n, 0);
        std::vector<uint16_t> lastC(n, NONE16), lastD1(2 * n, NONE16), lastD2(2 * n, NONE16);

        auto dsuFind = [&](uint16_t x) {
            while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
            return x;
        };
        auto dsuUnite = [&](uint16_t a, uint16_t b) {
            a = dsuFind(a); b = dsuFind(b);
            if (a != b) parent[b] = a;
        };

        for (int r = 0; r < n; ++r) {
            uint16_t curRSeg = 0;
            for (int c = 0; c < n; ++c) {
                if (wallAt(r, c)) continue;
                const uint16_t id = static_cast<uint16_t>(cells.size());
                parent.push_back(id);

                if (c > 0 && !wallAt(r, c - 1)) dsuUnite(static_cast<uint16_t>(id - 1), id);
                else curRSeg = static_cast<uint16_t>(rSegCnt++);

                if (r > 0 && !wallAt(r - 1, c)) dsuUnite(lastC[c], id);
                else curColSeg[c] = static_cast<uint16_t>(cSegCnt++);
                lastC[c] = id;

                const int d1Key = r - c + n;
                if (r > 0 && c > 0 && !wallAt(r - 1, c - 1)) dsuUnite(lastD1[d1Key], id);
                else curD1Seg[d1Key] = static_cast<uint16_t>(d1SegCnt++);
                lastD1[d1Key] = id;

                const int d2Key = r + c;
                if (r > 0 && c + 1 < n && !wallAt(r - 1, c + 1)) dsuUnite(lastD2[d2Key], id);
                else curD2Seg[d2Key] = static_cast<uint16_t>(d2SegCnt++);
                lastD2[d2Key] = id;

                cells.push_back({
                    static_cast<uint8_t>(r), static_cast<uint8_t>(c),
                    curRSeg, curColSeg[c], curD1Seg[d1Key], curD2Seg[d2Key]
                });
            }
        }

        const int total = static_cast<int>(cells.size());
        if (total == 0) return {};

        std::vector<uint16_t> rootToComp(total, NONE16);
        for (int i = 0; i < total; ++i) {
            const uint16_t root = dsuFind(static_cast<uint16_t>(i));
            if (rootToComp[root] == NONE16) {
                rootToComp[root] = static_cast<uint16_t>(comps.size());
                comps.emplace_back();
            }
            comps[rootToComp[root]].push_back(i);
        }
    }

    std::vector<std::pair<int, int>> fixedCoords;
    std::vector<int> cliqueCompIds, hardCompIds;
    for (int i = 0; i < static_cast<int>(comps.size()); ++i) {
        if (comps[i].size() == 1) {
            const GlobalCell& gc = cells[comps[i][0]];
            fixedCoords.emplace_back(gc.r, gc.c);
        } else if (isSingleLineClique(cells, comps[i])) {
            cliqueCompIds.push_back(i);
        } else {
            hardCompIds.push_back(i);
        }
    }

    if (hardCompIds.empty() && cliqueCompIds.empty()) return {std::move(fixedCoords)};

    std::vector<FlatCompResult> prevParts;
    prevParts.reserve(cliqueCompIds.size() + (hardCompIds.empty() ? 0 : hardCompIds.size() - 1));
    for (int cid : cliqueCompIds) {
        const auto& comp = comps[cid];
        FlatCompResult res{1, {}};
        res.flatCoords.reserve(comp.size());
        for (int id : comp) {
            const GlobalCell& gc = cells[id];
            res.flatCoords.push_back(static_cast<uint16_t>((static_cast<uint16_t>(gc.r) << 8) | gc.c));
        }
        prevParts.push_back(std::move(res));
    }

    if (hardCompIds.empty()) {
        cells.clear(); cells.shrink_to_fit();
        comps.clear(); comps.shrink_to_fit();

        size_t totalSols = 1, totalQueens = fixedCoords.size();
        for (const auto& p : prevParts) { totalSols *= p.flatCoords.size(); ++totalQueens; }
        std::vector<std::vector<std::pair<int, int>>> out;
        out.reserve(totalSols);
        std::vector<std::pair<int, int>> curBoard;
        curBoard.reserve(totalQueens);
        for (const auto& p : fixedCoords) curBoard.push_back(p);

        EmitContext ctx{&fixedCoords, &prevParts, &curBoard, &out, totalQueens};
        ctx.emit(nullptr, nullptr, 0);
        return out;
    }

    std::sort(hardCompIds.begin(), hardCompIds.end(), [&](int a, int b) {
        return comps[a].size() < comps[b].size();
    });

    auto scratch = std::make_unique<SegScratch>(rSegCnt, cSegCnt, d1SegCnt, d2SegCnt);
    for (size_t i = 0; i + 1 < hardCompIds.size(); ++i) {
        prevParts.push_back(makeSolver(cells, comps[hardCompIds[i]], *scratch)->solveFlat());
        if (prevParts.back().flatCoords.empty()) return {};
    }

    const int lastCid = hardCompIds.back();
    auto lastSolver = makeSolver(cells, comps[lastCid], *scratch);
    scratch.reset();
    cells.clear(); cells.shrink_to_fit();
    comps.clear(); comps.shrink_to_fit();
    cliqueCompIds.clear(); cliqueCompIds.shrink_to_fit();
    hardCompIds.clear(); hardCompIds.shrink_to_fit();
    return runLastAndStream(*lastSolver, fixedCoords, prevParts);
}