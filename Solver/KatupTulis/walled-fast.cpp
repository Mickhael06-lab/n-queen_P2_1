#include "nqueens.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace {

static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }
static inline int clz64(uint64_t x) { return __builtin_clzll(x); }
static inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }

template <int W>
struct Bits {
    uint64_t w[W] = {};

    inline bool any() const {
        uint64_t acc = 0;
        for (int i = 0; i < W; ++i) acc |= w[i];
        return acc != 0;
    }
    inline bool none() const { return !any(); }

    inline int popcount() const {
        int s = 0;
        for (int i = 0; i < W; ++i) s += popcnt64(w[i]);
        return s;
    }

    inline bool isSingle() const {
        int found = 0;
        for (int i = 0; i < W; ++i) {
            if (w[i]) {
                if (found || (w[i] & (w[i] - 1))) return false;
                found = 1;
            }
        }
        return found == 1;
    }

    inline int ctz() const {
        for (int i = 0; i < W; ++i) {
            if (w[i]) return (i << 6) + ctz64(w[i]);
        }
        return -1;
    }

    inline int popLsb() {
        for (int i = 0; i < W; ++i) {
            if (w[i]) {
                int b = ctz64(w[i]);
                w[i] &= w[i] - 1;
                return (i << 6) + b;
            }
        }
        return -1;
    }

    inline int popMsb() {
        for (int i = W - 1; i >= 0; --i) {
            if (w[i]) {
                int b = 63 - clz64(w[i]);
                w[i] ^= (1ULL << b);
                return (i << 6) + b;
            }
        }
        return -1;
    }

    inline void set(int idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    inline void clear(int idx) { w[idx >> 6] &= ~(1ULL << (idx & 63)); }

    inline Bits operator&(const Bits& o) const {
        Bits r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    inline Bits operator|(const Bits& o) const {
        Bits r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] | o.w[i];
        return r;
    }
    inline Bits andNot(const Bits& o) const {
        Bits r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] & ~o.w[i];
        return r;
    }
    inline Bits& operator&=(const Bits& o) {
        for (int i = 0; i < W; ++i) w[i] &= o.w[i];
        return *this;
    }
    inline Bits& operator|=(const Bits& o) {
        for (int i = 0; i < W; ++i) w[i] |= o.w[i];
        return *this;
    }
};

template <>
struct Bits<1> {
    uint64_t w = 0;

    inline bool any() const { return w != 0; }
    inline bool none() const { return w == 0; }
    inline int popcount() const { return popcnt64(w); }
    inline bool isSingle() const { return w != 0 && (w & (w - 1)) == 0; }
    inline int ctz() const { return ctz64(w); }
    inline int popLsb() {
        int b = ctz64(w);
        w &= w - 1;
        return b;
    }
    inline int popMsb() {
        int b = 63 - clz64(w);
        w ^= (1ULL << b);
        return b;
    }
    inline void set(int idx) { w |= (1ULL << idx); }
    inline void clear(int idx) { w &= ~(1ULL << idx); }

    inline Bits operator&(const Bits& o) const { return {w & o.w}; }
    inline Bits operator|(const Bits& o) const { return {w | o.w}; }
    inline Bits andNot(const Bits& o) const { return {w & ~o.w}; }
    inline Bits& operator&=(const Bits& o) { w &= o.w; return *this; }
    inline Bits& operator|=(const Bits& o) { w |= o.w; return *this; }
};

template <>
struct Bits<2> {
    uint64_t w0 = 0, w1 = 0;

    inline bool any() const { return (w0 | w1) != 0; }
    inline bool none() const { return (w0 | w1) == 0; }
    inline int popcount() const { return popcnt64(w0) + popcnt64(w1); }
    inline bool isSingle() const {
        return ((w0 != 0) != (w1 != 0)) &&
               (((w0 & (w0 - 1)) | (w1 & (w1 - 1))) == 0);
    }
    inline int ctz() const { return w0 ? ctz64(w0) : 64 + ctz64(w1); }
    inline int popLsb() {
        if (w0) {
            int b = ctz64(w0);
            w0 &= w0 - 1;
            return b;
        }
        int b = ctz64(w1);
        w1 &= w1 - 1;
        return 64 + b;
    }
    inline int popMsb() {
        if (w1) {
            int b = 63 - clz64(w1);
            w1 ^= (1ULL << b);
            return 64 + b;
        }
        int b = 63 - clz64(w0);
        w0 ^= (1ULL << b);
        return b;
    }
    inline void set(int idx) {
        if (idx < 64) w0 |= (1ULL << idx);
        else w1 |= (1ULL << (idx - 64));
    }
    inline void clear(int idx) {
        if (idx < 64) w0 &= ~(1ULL << idx);
        else w1 &= ~(1ULL << (idx - 64));
    }

    inline Bits operator&(const Bits& o) const { return {w0 & o.w0, w1 & o.w1}; }
    inline Bits operator|(const Bits& o) const { return {w0 | o.w0, w1 | o.w1}; }
    inline Bits andNot(const Bits& o) const { return {w0 & ~o.w0, w1 & ~o.w1}; }
    inline Bits& operator&=(const Bits& o) { w0 &= o.w0; w1 &= o.w1; return *this; }
    inline Bits& operator|=(const Bits& o) { w0 |= o.w0; w1 |= o.w1; return *this; }
};

static inline void sortPairsSmall(std::vector<std::pair<int, int>>& v) {
    const int n = static_cast<int>(v.size());
    for (int i = 1; i < n; ++i) {
        auto key = v[i];
        int j = i - 1;
        while (j >= 0 && key < v[j]) {
            v[j + 1] = v[j];
            --j;
        }
        v[j + 1] = key;
    }
}

struct NoWallSolver {
    int n = 0;
    uint64_t allMask = 0;
    uint8_t colOfRow[64]{};
    size_t halfCount = 0;
    std::vector<std::vector<std::pair<int, int>>> out;

    void countDfs(int r, uint64_t cols, uint64_t d1, uint64_t d2) {
        uint64_t avail = ~(cols | d1 | d2) & allMask;
        if (r == n - 1) {
            if (avail) ++halfCount;
            return;
        }
        while (avail) {
            uint64_t bit = avail & (~avail + 1ULL);
            avail ^= bit;
            countDfs(r + 1, cols | bit, (d1 | bit) << 1, (d2 | bit) >> 1);
        }
    }

    inline void emitPair() {
        out.emplace_back(n);
        auto& a = out.back();
        for (int r = 0; r < n; ++r) a[r] = {r, static_cast<int>(colOfRow[r])};

        out.emplace_back(n);
        auto& b = out.back();
        const int nm1 = n - 1;
        for (int r = 0; r < n; ++r) b[r] = {r, nm1 - static_cast<int>(colOfRow[r])};
    }

    void emitDfs(int r, uint64_t cols, uint64_t d1, uint64_t d2) {
        uint64_t avail = ~(cols | d1 | d2) & allMask;
        if (r == n - 1) {
            if (avail) {
                colOfRow[r] = static_cast<uint8_t>(ctz64(avail));
                emitPair();
            }
            return;
        }
        while (avail) {
            uint64_t bit = avail & (~avail + 1ULL);
            avail ^= bit;
            colOfRow[r] = static_cast<uint8_t>(ctz64(bit));
            emitDfs(r + 1, cols | bit, (d1 | bit) << 1, (d2 | bit) >> 1);
        }
    }

    std::vector<std::vector<std::pair<int, int>>> run(int boardN) {
        n = boardN;
        allMask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        halfCount = 0;

        static constexpr size_t kExactHalf[17] = {
            0, 0, 0, 0, 1, 5, 2, 20, 46, 176, 362, 1340, 7100, 36856, 182798, 1139592, 7386256
        };

        const int half = n >> 1;
        if (n <= 16) {
            halfCount = kExactHalf[n];
        } else {
            for (int c0 = 0; c0 < half; ++c0) {
                uint64_t b0 = 1ULL << c0;
                countDfs(1, b0, b0 << 1, b0 >> 1);
            }
            if (n & 1) {
                const int mid = half;
                uint64_t b0 = 1ULL << mid;
                for (int c1 = 0; c1 <= mid - 2; ++c1) {
                    uint64_t b1 = 1ULL << c1;
                    countDfs(2, b0 | b1, ((b0 << 1) | b1) << 1, ((b0 >> 1) | b1) >> 1);
                }
            }
        }

        out.reserve(halfCount * 2);

        for (int c0 = 0; c0 < half; ++c0) {
            uint64_t b0 = 1ULL << c0;
            colOfRow[0] = static_cast<uint8_t>(c0);
            emitDfs(1, b0, b0 << 1, b0 >> 1);
        }
        if (n & 1) {
            const int mid = half;
            uint64_t b0 = 1ULL << mid;
            colOfRow[0] = static_cast<uint8_t>(mid);
            for (int c1 = 0; c1 <= mid - 2; ++c1) {
                uint64_t b1 = 1ULL << c1;
                colOfRow[1] = static_cast<uint8_t>(c1);
                emitDfs(2, b0 | b1, ((b0 << 1) | b1) << 1, ((b0 >> 1) | b1) >> 1);
            }
        }
        return std::move(out);
    }
};

struct CellInfo {
    int origId;
    int r, c;
    int seg[4];
};

struct FlatComp {
    int k = 0;
    std::vector<int> data;
};

template <int W, int SW>
struct CompSolver {
    using CellBits = Bits<W>;
    using SegBits = Bits<SW>;

    int m_ = 0;
    int cnt0_ = 0;
    int cnt1_ = 0;
    CellBits allMask_;
    SegBits allSeg0_;
    SegBits allSeg1_;

    std::vector<int> origId_;
    std::vector<std::pair<int, int>> coord_;
    std::vector<int> cellSeg0_;
    std::vector<int> cellSeg1_;
    std::vector<CellBits> nonAttack_;
    std::vector<CellBits> segMask0_;
    std::vector<CellBits> segMask1_;

    std::vector<int> cur_;

    std::vector<std::vector<std::pair<int, int>>>* directOut_ = nullptr;
    const std::vector<std::pair<int, int>>* forcedPrefix_ = nullptr;
    const std::vector<FlatComp>* prevComps_ = nullptr;
    const std::vector<std::pair<int, int>>* cellCoords_ = nullptr;
    std::vector<std::pair<int, int>>* streamBoard_ = nullptr;
    int prevOffset_ = 0;

    std::vector<int>* flatOut_ = nullptr;
    int maxQ_ = 0;

    void init(const std::vector<CellInfo>& comp) {
        m_ = static_cast<int>(comp.size());

        std::array<std::vector<int>, 4> localSeg;
        std::array<std::vector<int>, 4> segSizes;
        std::array<int, 4> segCount = {0, 0, 0, 0};

        std::vector<std::pair<int, int>> tmp(m_);
        for (int ax = 0; ax < 4; ++ax) {
            localSeg[ax].resize(m_);
            for (int i = 0; i < m_; ++i) tmp[i] = {comp[i].seg[ax], i};
            std::sort(tmp.begin(), tmp.end());
            int id = -1, prev = -1;
            for (int i = 0; i < m_; ++i) {
                if (i == 0 || tmp[i].first != prev) {
                    ++id;
                    prev = tmp[i].first;
                    segSizes[ax].push_back(0);
                }
                localSeg[ax][tmp[i].second] = id;
                ++segSizes[ax][id];
            }
            segCount[ax] = id + 1;
        }

        int axOrder[4] = {0, 1, 2, 3};
        std::sort(axOrder, axOrder + 4, [&](int a, int b) {
            return segCount[a] < segCount[b];
        });
        const int ax0 = axOrder[0];
        const int ax1 = axOrder[1];
        cnt0_ = segCount[ax0];
        cnt1_ = segCount[ax1];

        std::vector<int> perm(m_);
        std::vector<int> deg(m_);
        for (int i = 0; i < m_; ++i) {
            perm[i] = i;
            deg[i] = (segSizes[0][localSeg[0][i]] - 1) +
                     (segSizes[1][localSeg[1][i]] - 1) +
                     (segSizes[2][localSeg[2][i]] - 1) +
                     (segSizes[3][localSeg[3][i]] - 1);
        }
        std::sort(perm.begin(), perm.end(), [&](int a, int b) {
            if (deg[a] != deg[b]) return deg[a] > deg[b];
            return a < b;
        });

        origId_.resize(m_);
        coord_.resize(m_);
        cellSeg0_.resize(m_);
        cellSeg1_.resize(m_);
        allMask_ = CellBits{};
        for (int u = 0; u < m_; ++u) {
            int oldIdx = perm[u];
            origId_[u] = comp[oldIdx].origId;
            coord_[u] = {comp[oldIdx].r, comp[oldIdx].c};
            cellSeg0_[u] = localSeg[ax0][oldIdx];
            cellSeg1_[u] = localSeg[ax1][oldIdx];
            allMask_.set(u);
        }

        allSeg0_ = SegBits{};
        for (int s = 0; s < cnt0_; ++s) allSeg0_.set(s);
        allSeg1_ = SegBits{};
        for (int s = 0; s < cnt1_; ++s) allSeg1_.set(s);

        std::array<std::vector<CellBits>, 4> axMasks;
        for (int ax = 0; ax < 4; ++ax) {
            axMasks[ax].assign(segCount[ax], CellBits{});
            for (int u = 0; u < m_; ++u) {
                axMasks[ax][localSeg[ax][perm[u]]].set(u);
            }
        }

        nonAttack_.resize(m_);
        for (int u = 0; u < m_; ++u) {
            int oldIdx = perm[u];
            CellBits atk = axMasks[0][localSeg[0][oldIdx]] |
                           axMasks[1][localSeg[1][oldIdx]] |
                           axMasks[2][localSeg[2][oldIdx]] |
                           axMasks[3][localSeg[3][oldIdx]];
            nonAttack_[u] = allMask_.andNot(atk);
        }

        segMask0_ = std::move(axMasks[ax0]);
        segMask1_ = std::move(axMasks[ax1]);
        cur_.resize(cnt0_ + 2);
    }

    int computeLowerBound() const {
        int best = 0;
        {
            CellBits av = allMask_;
            int cnt = 0;
            while (av.any()) {
                int bestU = -1, minAtk = 1000000000;
                CellBits it = av;
                while (it.any()) {
                    int u = it.popMsb();
                    int atk = av.andNot(nonAttack_[u]).popcount();
                    if (atk < minAtk) {
                        minAtk = atk;
                        bestU = u;
                        if (atk == 1) break;
                    }
                }
                ++cnt;
                av &= nonAttack_[bestU];
            }
            best = cnt;
        }
        if (best >= cnt0_) return best;

        uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (static_cast<uint64_t>(m_) << 32) ^
                       static_cast<uint64_t>(cnt0_);
        auto nextRng = [&]() -> uint64_t {
            rng ^= rng >> 12;
            rng ^= rng << 25;
            rng ^= rng >> 27;
            return rng * 0x2545f4914f6cdd1dULL;
        };

        for (int t = 0; t < 12 && best < cnt0_; ++t) {
            CellBits av = allMask_;
            SegBits r0 = allSeg0_;
            int cnt = 0;
            while (av.any()) {
                int bestS = -1, minSz = 1000000000, ties = 0;
                SegBits it = r0;
                while (it.any()) {
                    int s = it.popLsb();
                    CellBits m = av & segMask0_[s];
                    if (m.none()) {
                        r0.clear(s);
                        continue;
                    }
                    int sz = m.popcount();
                    if (sz < minSz) {
                        minSz = sz;
                        bestS = s;
                        ties = 1;
                    } else if (sz == minSz && (nextRng() % static_cast<uint64_t>(++ties)) == 0) {
                        bestS = s;
                    }
                }
                if (bestS < 0) break;
                CellBits cand = av & segMask0_[bestS];
                int pickU = -1, minAtk = 1000000000, uTies = 0;
                while (cand.any()) {
                    int u = cand.popMsb();
                    int atk = av.andNot(nonAttack_[u]).popcount();
                    if (atk < minAtk) {
                        minAtk = atk;
                        pickU = u;
                        uTies = 1;
                    } else if (atk == minAtk && (nextRng() % static_cast<uint64_t>(++uTies)) == 0) {
                        pickU = u;
                    }
                }
                ++cnt;
                av &= nonAttack_[pickU];
                r0.clear(bestS);
            }
            if (cnt > best) best = cnt;
        }
        return best;
    }

    bool existsRec(CellBits avail, int need, SegBits rem0, SegBits rem1) const {
        while (true) {
            if (need == 0) return true;
            if (need == 1) return avail.any();
            if (need == 2) {
                CellBits rem = avail;
                while (rem.any()) {
                    int u = rem.popMsb();
                    if ((rem & nonAttack_[u]).any()) return true;
                }
                return false;
            }
            if (avail.popcount() < need) return false;

            bool propagated = false;

            int alive0 = rem0.popcount();
            if (alive0 < need) return false;
            int slack0 = alive0 - need;
            int bestS0 = -1, bestSz0 = 1000000000;
            {
                SegBits it = rem0;
                while (it.any()) {
                    int s = it.popLsb();
                    CellBits m = avail & segMask0_[s];
                    if (m.none()) {
                        rem0.clear(s);
                        if (--slack0 < 0) return false;
                        continue;
                    }
                    if (m.isSingle()) {
                        int u = m.ctz();
                        if (slack0 == 0 || avail.andNot(nonAttack_[u]).popcount() <= 2) {
                            avail &= nonAttack_[u];
                            rem0.clear(s);
                            rem1.clear(cellSeg1_[u]);
                            --need;
                            propagated = true;
                            break;
                        }
                        if (1 < bestSz0) { bestSz0 = 1; bestS0 = s; }
                    } else {
                        int sz = m.popcount();
                        if (sz < bestSz0) { bestSz0 = sz; bestS0 = s; }
                    }
                }
            }
            if (propagated) continue;
            if (slack0 == 0 && bestSz0 == 1) {
                int u = (avail & segMask0_[bestS0]).ctz();
                avail &= nonAttack_[u];
                rem0.clear(bestS0);
                rem1.clear(cellSeg1_[u]);
                --need;
                continue;
            }

            int alive1 = rem1.popcount();
            if (alive1 < need) return false;
            int slack1 = alive1 - need;
            int bestS1 = -1, bestSz1 = 1000000000;
            {
                SegBits it = rem1;
                while (it.any()) {
                    int s = it.popLsb();
                    CellBits m = avail & segMask1_[s];
                    if (m.none()) {
                        rem1.clear(s);
                        if (--slack1 < 0) return false;
                        continue;
                    }
                    if (m.isSingle()) {
                        int u = m.ctz();
                        if (slack1 == 0 || avail.andNot(nonAttack_[u]).popcount() <= 2) {
                            avail &= nonAttack_[u];
                            rem0.clear(cellSeg0_[u]);
                            rem1.clear(s);
                            --need;
                            propagated = true;
                            break;
                        }
                        if (1 < bestSz1) { bestSz1 = 1; bestS1 = s; }
                    } else {
                        int sz = m.popcount();
                        if (sz < bestSz1) { bestSz1 = sz; bestS1 = s; }
                    }
                }
            }
            if (propagated) continue;
            if (slack1 == 0 && bestSz1 == 1) {
                int u = (avail & segMask1_[bestS1]).ctz();
                avail &= nonAttack_[u];
                rem0.clear(cellSeg0_[u]);
                rem1.clear(bestS1);
                --need;
                continue;
            }

            int br0 = bestSz0 + (slack0 > 0 ? 1 : 0);
            int br1 = bestSz1 + (slack1 > 0 ? 1 : 0);
            bool useAx1 = (br1 < br0) || (br1 == br0 && slack1 < slack0);
            int chosenBr = useAx1 ? br1 : br0;
            int minSlack = (slack0 < slack1) ? slack0 : slack1;

            if (minSlack > 0) {
                CellBits rem = avail;
                int cliques = 0;
                CellBits bestClique;
                int bestCSz = 1000000000;
                while (rem.any()) {
                    if (++cliques > need) break;
                    int u = rem.popLsb();
                    CellBits clq;
                    clq.set(u);
                    int csz = 1;
                    CellBits cand = rem.andNot(nonAttack_[u]);
                    while (cand.any()) {
                        int v = cand.popLsb();
                        rem.clear(v);
                        clq.set(v);
                        ++csz;
                        cand = cand.andNot(nonAttack_[v]);
                    }
                    if (csz < bestCSz) {
                        bestCSz = csz;
                        bestClique = clq;
                    }
                }
                if (cliques < need) return false;
                if (cliques == need) {
                    if (bestCSz == 1) {
                        int u = bestClique.ctz();
                        avail &= nonAttack_[u];
                        rem0.clear(cellSeg0_[u]);
                        rem1.clear(cellSeg1_[u]);
                        --need;
                        continue;
                    }
                    if (bestCSz < chosenBr) {
                        while (bestClique.any()) {
                            int u = bestClique.popMsb();
                            SegBits nr0 = rem0; nr0.clear(cellSeg0_[u]);
                            SegBits nr1 = rem1; nr1.clear(cellSeg1_[u]);
                            if (existsRec(avail & nonAttack_[u], need - 1, nr0, nr1)) return true;
                        }
                        return false;
                    }
                }
            }

            if (!useAx1) {
                CellBits cand = avail & segMask0_[bestS0];
                SegBits baseR0 = rem0; baseR0.clear(bestS0);
                while (cand.any()) {
                    int u = cand.popMsb();
                    SegBits nr1 = rem1; nr1.clear(cellSeg1_[u]);
                    if (existsRec(avail & nonAttack_[u], need - 1, baseR0, nr1)) return true;
                }
                if (slack0 > 0) {
                    return existsRec(avail.andNot(segMask0_[bestS0]), need, baseR0, rem1);
                }
                return false;
            } else {
                CellBits cand = avail & segMask1_[bestS1];
                SegBits baseR1 = rem1; baseR1.clear(bestS1);
                while (cand.any()) {
                    int u = cand.popMsb();
                    SegBits nr0 = rem0; nr0.clear(cellSeg0_[u]);
                    if (existsRec(avail & nonAttack_[u], need - 1, nr0, baseR1)) return true;
                }
                if (slack1 > 0) {
                    return existsRec(avail.andNot(segMask1_[bestS1]), need, rem0, baseR1);
                }
                return false;
            }
        }
    }

    void expandStream(int idx, int offset) {
        if (idx == static_cast<int>(prevComps_->size())) {
            directOut_->push_back(*streamBoard_);
            sortPairsSmall(directOut_->back());
            return;
        }
        const auto& fc = (*prevComps_)[idx];
        const int k = fc.k;
        const size_t total = fc.data.size();
        for (size_t pos = 0; pos < total; pos += static_cast<size_t>(k)) {
            for (int j = 0; j < k; ++j) {
                (*streamBoard_)[offset + j] = (*cellCoords_)[fc.data[pos + j]];
            }
            expandStream(idx + 1, offset + k);
        }
    }

    inline void emitSolution() {
        if (flatOut_) {
            for (int i = 0; i < maxQ_; ++i) flatOut_->push_back(origId_[cur_[i]]);
        } else if (!prevComps_) {
            const int pref = static_cast<int>(forcedPrefix_->size());
            directOut_->emplace_back(pref + maxQ_);
            auto& dst = directOut_->back();
            for (int i = 0; i < pref; ++i) dst[i] = (*forcedPrefix_)[i];
            for (int i = 0; i < maxQ_; ++i) dst[pref + i] = coord_[cur_[i]];
            sortPairsSmall(dst);
        } else {
            for (int i = 0; i < maxQ_; ++i) (*streamBoard_)[prevOffset_ + i] = coord_[cur_[i]];
            expandStream(0, prevOffset_ + maxQ_);
        }
    }

    void enumRec(CellBits avail, int placed, int need, SegBits rem0, SegBits rem1) {
        while (true) {
            if (need == 0) {
                emitSolution();
                return;
            }
            if (need == 1) {
                CellBits m = avail;
                while (m.any()) {
                    cur_[placed] = m.popLsb();
                    emitSolution();
                }
                return;
            }
            if (need == 2) {
                CellBits rem = avail;
                while (rem.any()) {
                    int u = rem.popLsb();
                    CellBits partners = rem & nonAttack_[u];
                    while (partners.any()) {
                        cur_[placed] = u;
                        cur_[placed + 1] = partners.popLsb();
                        emitSolution();
                    }
                }
                return;
            }
            if (avail.popcount() < need) return;

            bool propagated = false;

            int alive0 = rem0.popcount();
            if (alive0 < need) return;
            int slack0 = alive0 - need;
            int bestS0 = -1, bestSz0 = 1000000000;
            {
                SegBits it = rem0;
                while (it.any()) {
                    int s = it.popLsb();
                    CellBits m = avail & segMask0_[s];
                    if (m.none()) {
                        rem0.clear(s);
                        if (--slack0 < 0) return;
                        continue;
                    }
                    if (m.isSingle()) {
                        int u = m.ctz();
                        if (slack0 == 0 || avail.andNot(nonAttack_[u]).isSingle()) {
                            cur_[placed++] = u;
                            avail &= nonAttack_[u];
                            rem0.clear(s);
                            rem1.clear(cellSeg1_[u]);
                            --need;
                            propagated = true;
                            break;
                        }
                        if (1 < bestSz0) { bestSz0 = 1; bestS0 = s; }
                    } else {
                        int sz = m.popcount();
                        if (sz < bestSz0) { bestSz0 = sz; bestS0 = s; }
                    }
                }
            }
            if (propagated) continue;
            if (slack0 == 0 && bestSz0 == 1) {
                int u = (avail & segMask0_[bestS0]).ctz();
                cur_[placed++] = u;
                avail &= nonAttack_[u];
                rem0.clear(bestS0);
                rem1.clear(cellSeg1_[u]);
                --need;
                continue;
            }

            int alive1 = rem1.popcount();
            if (alive1 < need) return;
            int slack1 = alive1 - need;
            int bestS1 = -1, bestSz1 = 1000000000;
            {
                SegBits it = rem1;
                while (it.any()) {
                    int s = it.popLsb();
                    CellBits m = avail & segMask1_[s];
                    if (m.none()) {
                        rem1.clear(s);
                        if (--slack1 < 0) return;
                        continue;
                    }
                    if (m.isSingle()) {
                        int u = m.ctz();
                        if (slack1 == 0 || avail.andNot(nonAttack_[u]).isSingle()) {
                            cur_[placed++] = u;
                            avail &= nonAttack_[u];
                            rem0.clear(cellSeg0_[u]);
                            rem1.clear(s);
                            --need;
                            propagated = true;
                            break;
                        }
                        if (1 < bestSz1) { bestSz1 = 1; bestS1 = s; }
                    } else {
                        int sz = m.popcount();
                        if (sz < bestSz1) { bestSz1 = sz; bestS1 = s; }
                    }
                }
            }
            if (propagated) continue;
            if (slack1 == 0 && bestSz1 == 1) {
                int u = (avail & segMask1_[bestS1]).ctz();
                cur_[placed++] = u;
                avail &= nonAttack_[u];
                rem0.clear(cellSeg0_[u]);
                rem1.clear(bestS1);
                --need;
                continue;
            }

            int br0 = bestSz0 + (slack0 > 0 ? 1 : 0);
            int br1 = bestSz1 + (slack1 > 0 ? 1 : 0);
            bool useAx1 = (br1 < br0) || (br1 == br0 && slack1 < slack0);
            int chosenBr = useAx1 ? br1 : br0;
            int minSlack = (slack0 < slack1) ? slack0 : slack1;

            if (minSlack > 0) {
                CellBits rem = avail;
                int cliques = 0;
                CellBits bestClique;
                int bestCSz = 1000000000;
                while (rem.any()) {
                    if (++cliques > need) break;
                    int u = rem.popLsb();
                    CellBits clq;
                    clq.set(u);
                    int csz = 1;
                    CellBits cand = rem.andNot(nonAttack_[u]);
                    while (cand.any()) {
                        int v = cand.popLsb();
                        rem.clear(v);
                        clq.set(v);
                        ++csz;
                        cand = cand.andNot(nonAttack_[v]);
                    }
                    if (csz < bestCSz) {
                        bestCSz = csz;
                        bestClique = clq;
                    }
                }
                if (cliques < need) return;
                if (cliques == need) {
                    if (bestCSz == 1) {
                        int u = bestClique.ctz();
                        cur_[placed++] = u;
                        avail &= nonAttack_[u];
                        rem0.clear(cellSeg0_[u]);
                        rem1.clear(cellSeg1_[u]);
                        --need;
                        continue;
                    }
                    if (bestCSz < chosenBr) {
                        while (bestClique.any()) {
                            int u = bestClique.popLsb();
                            SegBits nr0 = rem0; nr0.clear(cellSeg0_[u]);
                            SegBits nr1 = rem1; nr1.clear(cellSeg1_[u]);
                            cur_[placed] = u;
                            enumRec(avail & nonAttack_[u], placed + 1, need - 1, nr0, nr1);
                        }
                        return;
                    }
                }
            }

            if (!useAx1) {
                CellBits cand = avail & segMask0_[bestS0];
                SegBits baseR0 = rem0; baseR0.clear(bestS0);
                while (cand.any()) {
                    int u = cand.popLsb();
                    SegBits nr1 = rem1; nr1.clear(cellSeg1_[u]);
                    cur_[placed] = u;
                    enumRec(avail & nonAttack_[u], placed + 1, need - 1, baseR0, nr1);
                }
                if (slack0 > 0) {
                    enumRec(avail.andNot(segMask0_[bestS0]), placed, need, baseR0, rem1);
                }
                return;
            } else {
                CellBits cand = avail & segMask1_[bestS1];
                SegBits baseR1 = rem1; baseR1.clear(bestS1);
                while (cand.any()) {
                    int u = cand.popLsb();
                    SegBits nr0 = rem0; nr0.clear(cellSeg0_[u]);
                    cur_[placed] = u;
                    enumRec(avail & nonAttack_[u], placed + 1, need - 1, nr0, baseR1);
                }
                if (slack1 > 0) {
                    enumRec(avail.andNot(segMask1_[bestS1]), placed, need, rem0, baseR1);
                }
                return;
            }
        }
    }

    int findExactMaxQ() {
        int lb = computeLowerBound();
        while (lb < cnt0_ && existsRec(allMask_, lb + 1, allSeg0_, allSeg1_)) {
            ++lb;
        }
        maxQ_ = lb;
        return maxQ_;
    }

    int solveDirect(const std::vector<CellInfo>& comp,
                    const std::vector<std::pair<int, int>>& forcedPrefix,
                    std::vector<std::vector<std::pair<int, int>>>& out) {
        init(comp);
        findExactMaxQ();
        directOut_ = &out;
        forcedPrefix_ = &forcedPrefix;
        prevComps_ = nullptr;
        flatOut_ = nullptr;
        enumRec(allMask_, 0, maxQ_, allSeg0_, allSeg1_);
        return maxQ_;
    }

    int solveStreamLast(const std::vector<CellInfo>& comp,
                        const std::vector<std::pair<int, int>>& forcedPrefix,
                        const std::vector<FlatComp>& prevComps,
                        const std::vector<std::pair<int, int>>& cellCoords,
                        std::vector<std::vector<std::pair<int, int>>>& out) {
        init(comp);
        findExactMaxQ();
        size_t prevSols = 1;
        int totalQ = static_cast<int>(forcedPrefix.size()) + maxQ_;
        for (const auto& fc : prevComps) {
            totalQ += fc.k;
            prevSols *= (fc.data.size() / static_cast<size_t>(fc.k));
        }
        out.reserve(prevSols);

        std::vector<std::pair<int, int>> board(totalQ);
        prevOffset_ = static_cast<int>(forcedPrefix.size());
        for (int i = 0; i < prevOffset_; ++i) board[i] = forcedPrefix[i];

        directOut_ = &out;
        forcedPrefix_ = nullptr;
        prevComps_ = &prevComps;
        cellCoords_ = &cellCoords;
        streamBoard_ = &board;
        flatOut_ = nullptr;
        enumRec(allMask_, 0, maxQ_, allSeg0_, allSeg1_);
        return maxQ_;
    }

    int solveFlat(const std::vector<CellInfo>& comp, std::vector<int>& flatOut) {
        init(comp);
        findExactMaxQ();
        directOut_ = nullptr;
        forcedPrefix_ = nullptr;
        prevComps_ = nullptr;
        flatOut_ = &flatOut;
        enumRec(allMask_, 0, maxQ_, allSeg0_, allSeg1_);
        return maxQ_;
    }
};

template <int W, int SW, class Fn>
static int runSolverObj(Fn&& fn) {
    if constexpr (W <= 4 && SW <= 4) {
        CompSolver<W, SW> solver;
        return fn(solver);
    } else {
        auto solver = std::make_unique<CompSolver<W, SW>>();
        return fn(*solver);
    }
}

template <int W, class Fn>
static int dispatchSW(int maxSeg2, Fn&& fn) {
    if (maxSeg2 <= 64) return runSolverObj<W, 1>(fn);
    return runSolverObj<W, W>(fn);
}

static int estimateMaxSeg2(const std::vector<CellInfo>& comp) {
    const int m = static_cast<int>(comp.size());
    int counts[4] = {0, 0, 0, 0};
    std::vector<int> vals(m);
    for (int ax = 0; ax < 4; ++ax) {
        for (int i = 0; i < m; ++i) vals[i] = comp[i].seg[ax];
        std::sort(vals.begin(), vals.end());
        counts[ax] = static_cast<int>(std::unique(vals.begin(), vals.end()) - vals.begin());
    }
    std::sort(counts, counts + 4);
    return counts[1];
}

template <class Fn>
static int dispatchComp(const std::vector<CellInfo>& comp, Fn&& fn) {
    const int m = static_cast<int>(comp.size());
    if (m <= 64) return runSolverObj<1, 1>(fn);
    const int maxSeg2 = estimateMaxSeg2(comp);
    if (m <= 128)  return dispatchSW<2>(maxSeg2, fn);
    if (m <= 192)  return dispatchSW<3>(maxSeg2, fn);
    if (m <= 256)  return dispatchSW<4>(maxSeg2, fn);
    if (m <= 384)  return dispatchSW<6>(maxSeg2, fn);
    if (m <= 512)  return dispatchSW<8>(maxSeg2, fn);
    if (m <= 1024) return dispatchSW<16>(maxSeg2, fn);
    if (m <= 2048) return dispatchSW<32>(maxSeg2, fn);
    if (m <= 4096) return dispatchSW<64>(maxSeg2, fn);
    return dispatchSW<128>(maxSeg2, fn);
}

static inline bool attacks(const CellInfo& a, const CellInfo& b) {
    return a.seg[0] == b.seg[0] || a.seg[1] == b.seg[1] ||
           a.seg[2] == b.seg[2] || a.seg[3] == b.seg[3];
}

struct DSU {
    std::vector<int> p;
    explicit DSU(int n) : p(n) {
        for (int i = 0; i < n; ++i) p[i] = i;
    }
    int find(int x) {
        while (p[x] != x) {
            p[x] = p[p[x]];
            x = p[x];
        }
        return x;
    }
    void unite(int a, int b) {
        a = find(a);
        b = find(b);
        if (a != b) p[b] = a;
    }
};

static void combineFlat(int idx, int offset,
                        const std::vector<FlatComp>& comps,
                        const std::vector<std::pair<int, int>>& cellCoords,
                        std::vector<std::pair<int, int>>& cur,
                        std::vector<std::vector<std::pair<int, int>>>& out) {
    if (idx == static_cast<int>(comps.size())) {
        out.push_back(cur);
        sortPairsSmall(out.back());
        return;
    }
    const auto& fc = comps[idx];
    const int k = fc.k;
    const size_t total = fc.data.size();
    for (size_t pos = 0; pos < total; pos += static_cast<size_t>(k)) {
        for (int j = 0; j < k; ++j) {
            cur[offset + j] = cellCoords[fc.data[pos + j]];
        }
        combineFlat(idx + 1, offset + k, comps, cellCoords, cur, out);
    }
}

}

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
    if (n <= 0 || static_cast<int>(grid.size()) < n) return {};

    int wallCount = 0;
    int openCount = 0;
    for (int r = 0; r < n; ++r) {
        const int rowLen = static_cast<int>(grid[r].size());
        for (int c = 0; c < n; ++c) {
            if (c < rowLen && grid[r][c] != 'W') ++openCount;
            else ++wallCount;
        }
    }

    if (openCount == 0) return {};

    if (wallCount == 0 && n >= 4 && n <= 64) {
        NoWallSolver solver;
        return solver.run(n);
    }

    std::vector<int> gridId(n * n, -1);
    std::vector<CellInfo> cells;
    cells.reserve(openCount);
    std::vector<std::pair<int, int>> cellCoords;
    cellCoords.reserve(openCount);

    for (int r = 0; r < n; ++r) {
        const int rowLen = static_cast<int>(grid[r].size());
        for (int c = 0; c < n; ++c) {
            if (c < rowLen && grid[r][c] != 'W') {
                int id = static_cast<int>(cells.size());
                gridId[r * n + c] = id;
                cells.push_back({id, r, c, {-1, -1, -1, -1}});
                cellCoords.push_back({r, c});
            }
        }
    }

    DSU dsu(openCount);

    int nextSeg = 0;
    for (int r = 0; r < n; ++r) {
        int curS = -1, firstCell = -1;
        for (int c = 0; c < n; ++c) {
            int id = gridId[r * n + c];
            if (id < 0) {
                curS = -1;
                firstCell = -1;
            } else {
                if (curS < 0) {
                    curS = nextSeg++;
                    firstCell = id;
                } else {
                    dsu.unite(firstCell, id);
                }
                cells[id].seg[0] = curS;
            }
        }
    }

    nextSeg = 0;
    for (int c = 0; c < n; ++c) {
        int curS = -1, firstCell = -1;
        for (int r = 0; r < n; ++r) {
            int id = gridId[r * n + c];
            if (id < 0) {
                curS = -1;
                firstCell = -1;
            } else {
                if (curS < 0) {
                    curS = nextSeg++;
                    firstCell = id;
                } else {
                    dsu.unite(firstCell, id);
                }
                cells[id].seg[1] = curS;
            }
        }
    }

    nextSeg = 0;
    for (int diff = -(n - 1); diff <= n - 1; ++diff) {
        int r = (diff >= 0) ? diff : 0;
        int c = (diff >= 0) ? 0 : -diff;
        int curS = -1, firstCell = -1;
        while (r < n && c < n) {
            int id = gridId[r * n + c];
            if (id < 0) {
                curS = -1;
                firstCell = -1;
            } else {
                if (curS < 0) {
                    curS = nextSeg++;
                    firstCell = id;
                } else {
                    dsu.unite(firstCell, id);
                }
                cells[id].seg[2] = curS;
            }
            ++r;
            ++c;
        }
    }

    nextSeg = 0;
    for (int sum = 0; sum <= 2 * (n - 1); ++sum) {
        int r = (sum < n) ? 0 : (sum - n + 1);
        int c = sum - r;
        int curS = -1, firstCell = -1;
        while (r < n && c >= 0) {
            int id = gridId[r * n + c];
            if (id < 0) {
                curS = -1;
                firstCell = -1;
            } else {
                if (curS < 0) {
                    curS = nextSeg++;
                    firstCell = id;
                } else {
                    dsu.unite(firstCell, id);
                }
                cells[id].seg[3] = curS;
            }
            ++r;
            --c;
        }
    }

    std::vector<int>().swap(gridId);

    std::vector<int> rootToComp(openCount, -1);
    std::vector<std::vector<CellInfo>> rawComps;
    for (int i = 0; i < openCount; ++i) {
        int rt = dsu.find(i);
        if (rootToComp[rt] < 0) {
            rootToComp[rt] = static_cast<int>(rawComps.size());
            rawComps.emplace_back();
        }
        rawComps[rootToComp[rt]].push_back(cells[i]);
    }

    std::vector<CellInfo>().swap(cells);
    std::vector<int>().swap(rootToComp);
    std::vector<int>().swap(dsu.p);

    std::vector<std::pair<int, int>> forcedPrefix;
    std::vector<std::vector<CellInfo>> activeComps;
    activeComps.reserve(rawComps.size());

    for (auto& comp : rawComps) {
        const int sz = static_cast<int>(comp.size());
        if (sz == 1) {
            forcedPrefix.push_back({comp[0].r, comp[0].c});
        } else if (sz == 3) {
            bool a01 = attacks(comp[0], comp[1]);
            bool a02 = attacks(comp[0], comp[2]);
            bool a12 = attacks(comp[1], comp[2]);
            if (a01 && a02 && a12) {
                activeComps.push_back(std::move(comp));
            } else if (!a01) {
                forcedPrefix.push_back({comp[0].r, comp[0].c});
                forcedPrefix.push_back({comp[1].r, comp[1].c});
            } else if (!a02) {
                forcedPrefix.push_back({comp[0].r, comp[0].c});
                forcedPrefix.push_back({comp[2].r, comp[2].c});
            } else {
                forcedPrefix.push_back({comp[1].r, comp[1].c});
                forcedPrefix.push_back({comp[2].r, comp[2].c});
            }
        } else {
            activeComps.push_back(std::move(comp));
        }
    }
    std::vector<std::vector<CellInfo>>().swap(rawComps);

    std::vector<std::vector<std::pair<int, int>>> ans;

    if (activeComps.empty()) {
        if (forcedPrefix.empty()) return {};
        sortPairsSmall(forcedPrefix);
        ans.push_back(std::move(forcedPrefix));
        return ans;
    }

    auto isCliqueComp = [](const std::vector<CellInfo>& comp) -> bool {
        const int sz = static_cast<int>(comp.size());
        if (sz <= 2) return true;
        for (int ax = 0; ax < 4; ++ax) {
            bool same = true;
            int s0 = comp[0].seg[ax];
            for (int i = 1; i < sz; ++i) {
                if (comp[i].seg[ax] != s0) { same = false; break; }
            }
            if (same) return true;
        }
        if (sz <= 4) {
            for (int i = 0; i < sz; ++i)
                for (int j = i + 1; j < sz; ++j)
                    if (!attacks(comp[i], comp[j])) return false;
            return true;
        }
        return false;
    };

    if (activeComps.size() == 1) {
        const auto& comp = activeComps[0];
        if (isCliqueComp(comp)) {
            const int pref = static_cast<int>(forcedPrefix.size());
            ans.reserve(comp.size());
            for (const auto& cell : comp) {
                ans.emplace_back(pref + 1);
                auto& dst = ans.back();
                for (int i = 0; i < pref; ++i) dst[i] = forcedPrefix[i];
                dst[pref] = {cell.r, cell.c};
                sortPairsSmall(dst);
            }
        } else {
            dispatchComp(comp, [&](auto& solver) {
                return solver.solveDirect(comp, forcedPrefix, ans);
            });
        }
        return ans;
    }

    std::vector<FlatComp> cliqueComps;
    std::vector<std::vector<CellInfo>> hardComps;
    for (auto& comp : activeComps) {
        if (isCliqueComp(comp)) {
            FlatComp fc;
            fc.k = 1;
            fc.data.reserve(comp.size());
            for (const auto& cell : comp) fc.data.push_back(cell.origId);
            cliqueComps.push_back(std::move(fc));
        } else {
            hardComps.push_back(std::move(comp));
        }
    }
    std::vector<std::vector<CellInfo>>().swap(activeComps);

    if (hardComps.empty()) {
        size_t totalSols = 1;
        int totalQ = static_cast<int>(forcedPrefix.size()) + static_cast<int>(cliqueComps.size());
        for (const auto& fc : cliqueComps) totalSols *= fc.data.size();
        ans.reserve(totalSols);
        std::vector<std::pair<int, int>> cur(totalQ);
        const int pref = static_cast<int>(forcedPrefix.size());
        for (int i = 0; i < pref; ++i) cur[i] = forcedPrefix[i];
        combineFlat(0, pref, cliqueComps, cellCoords, cur, ans);
        return ans;
    }

    std::sort(hardComps.begin(), hardComps.end(), [](const auto& a, const auto& b) {
        return a.size() < b.size();
    });

    std::vector<FlatComp> prevComps = std::move(cliqueComps);
    prevComps.reserve(prevComps.size() + hardComps.size() - 1);

    for (size_t i = 0; i + 1 < hardComps.size(); ++i) {
        FlatComp fc;
        fc.k = dispatchComp(hardComps[i], [&](auto& solver) {
            return solver.solveFlat(hardComps[i], fc.data);
        });
        prevComps.push_back(std::move(fc));
    }

    std::vector<CellInfo> lastComp = std::move(hardComps.back());
    std::vector<std::vector<CellInfo>>().swap(hardComps);

    dispatchComp(lastComp, [&](auto& solver) {
        return solver.solveStreamLast(lastComp, forcedPrefix, prevComps, cellCoords, ans);
    });
    return ans;
}