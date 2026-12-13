#include "nqueens.h"
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace {

struct HolesCtx {
    int n;
    uint8_t order[16];
    uint32_t rowMask[16];
    int current[16];
};

inline bool pickMrvRow(int step, uint32_t cols, uint32_t diag1, uint32_t diag2,
                       const HolesCtx& ctx, int& outIdx, uint32_t& outAvail) {
    const int n = ctx.n;
    const int nm1 = n - 1;
    int bestIdx = -1;
    int bestCnt = 32;
    uint32_t bestAvail = 0;

    for (int i = step; i < n; ++i) {
        const int r = ctx.order[i];
        uint32_t avail = ctx.rowMask[r] & ~(cols | (diag1 >> (nm1 - r)) | (diag2 >> r));
        if (avail == 0) {
            return false;
        }
        int cnt = __builtin_popcount(avail);
        if (cnt < bestCnt) {
            bestCnt = cnt;
            bestIdx = i;
            bestAvail = avail;
            if (cnt == 1) {
                break;
            }
        }
    }

    outIdx = bestIdx;
    outAvail = bestAvail;
    return true;
}

std::size_t countDfs(int step, uint32_t cols, uint32_t diag1, uint32_t diag2, HolesCtx& ctx) {
    const int n = ctx.n;
    const int nm1 = n - 1;

    if (step == n - 2) {
        int r0 = ctx.order[n - 2];
        int r1 = ctx.order[n - 1];
        uint32_t a0 = ctx.rowMask[r0] & ~(cols | (diag1 >> (nm1 - r0)) | (diag2 >> r0));
        uint32_t a1 = ctx.rowMask[r1] & ~(cols | (diag1 >> (nm1 - r1)) | (diag2 >> r1));
        if (a0 == 0 || a1 == 0) {
            return 0;
        }
        if (__builtin_popcount(a1) < __builtin_popcount(a0)) {
            std::swap(r0, r1);
            std::swap(a0, a1);
        }
        const int d = (r0 > r1) ? (r0 - r1) : (r1 - r0);
        std::size_t total = 0;
        while (a0) {
            uint32_t bit = a0 & (~a0 + 1u);
            a0 ^= bit;
            uint32_t rem1 = a1 & ~(bit | (bit << d) | (bit >> d));
            total += static_cast<std::size_t>(__builtin_popcount(rem1));
        }
        return total;
    }

    int bestIdx = 0;
    uint32_t bestAvail = 0;
    if (!pickMrvRow(step, cols, diag1, diag2, ctx, bestIdx, bestAvail)) {
        return 0;
    }

    const uint8_t chosen = ctx.order[bestIdx];
    ctx.order[bestIdx] = ctx.order[step];
    ctx.order[step] = chosen;

    const int r = chosen;
    const int s1 = nm1 - r;
    const int s2 = r;

    std::size_t total = 0;
    while (bestAvail) {
        uint32_t bit = bestAvail & (~bestAvail + 1u);
        bestAvail ^= bit;
        total += countDfs(step + 1, cols | bit, diag1 | (bit << s1), diag2 | (bit << s2), ctx);
    }

    ctx.order[step] = ctx.order[bestIdx];
    ctx.order[bestIdx] = chosen;
    return total;
}

void fillDfs(int step, uint32_t cols, uint32_t diag1, uint32_t diag2,
             HolesCtx& ctx, std::vector<std::vector<int>>& results) {
    const int n = ctx.n;
    const int nm1 = n - 1;

    if (step == n - 2) {
        int r0 = ctx.order[n - 2];
        int r1 = ctx.order[n - 1];
        uint32_t a0 = ctx.rowMask[r0] & ~(cols | (diag1 >> (nm1 - r0)) | (diag2 >> r0));
        uint32_t a1 = ctx.rowMask[r1] & ~(cols | (diag1 >> (nm1 - r1)) | (diag2 >> r1));
        if (a0 == 0 || a1 == 0) {
            return;
        }
        if (__builtin_popcount(a1) < __builtin_popcount(a0)) {
            std::swap(r0, r1);
            std::swap(a0, a1);
        }
        const int d = (r0 > r1) ? (r0 - r1) : (r1 - r0);
        while (a0) {
            uint32_t bit = a0 & (~a0 + 1u);
            a0 ^= bit;
            uint32_t rem1 = a1 & ~(bit | (bit << d) | (bit >> d));
            if (rem1) {
                ctx.current[r0] = __builtin_ctz(bit);
                do {
                    uint32_t b1 = rem1 & (~rem1 + 1u);
                    rem1 ^= b1;
                    ctx.current[r1] = __builtin_ctz(b1);
                    results.emplace_back(ctx.current, ctx.current + n);
                } while (rem1);
            }
        }
        return;
    }

    int bestIdx = 0;
    uint32_t bestAvail = 0;
    if (!pickMrvRow(step, cols, diag1, diag2, ctx, bestIdx, bestAvail)) {
        return;
    }

    const uint8_t chosen = ctx.order[bestIdx];
    ctx.order[bestIdx] = ctx.order[step];
    ctx.order[step] = chosen;

    const int r = chosen;
    const int s1 = nm1 - r;
    const int s2 = r;

    while (bestAvail) {
        uint32_t bit = bestAvail & (~bestAvail + 1u);
        bestAvail ^= bit;
        ctx.current[r] = __builtin_ctz(bit);
        fillDfs(step + 1, cols | bit, diag1 | (bit << s1), diag2 | (bit << s2), ctx, results);
    }

    ctx.order[step] = ctx.order[bestIdx];
    ctx.order[bestIdx] = chosen;
}

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
    if (n <= 0 || n > 16 || static_cast<int>(grid.size()) != n) {
        return {};
    }
    for (int r = 0; r < n; ++r) {
        if (static_cast<int>(grid[r].size()) != n) {
            return {};
        }
    }
    if (n == 1) {
        return (grid[0][0] == '.') ? std::vector<std::vector<int>>{{0}} : std::vector<std::vector<int>>{};
    }
    if (n == 2 || n == 3) {
        return {};
    }

    HolesCtx ctx{};
    ctx.n = n;

    uint8_t rowCount[16];
    uint32_t freeColsUnion = 0;
    const uint32_t fullMask = (1u << n) - 1u;

    for (int r = 0; r < n; ++r) {
        uint32_t mask = 0;
        uint8_t cnt = 0;
        for (int c = 0; c < n; ++c) {
            if (grid[r][c] == '.') {
                mask |= (1u << c);
                ++cnt;
            }
        }
        if (cnt == 0) {
            return {};
        }
        ctx.rowMask[r] = mask;
        rowCount[r] = cnt;
        ctx.order[r] = static_cast<uint8_t>(r);
        freeColsUnion |= mask;
    }

    if (freeColsUnion != fullMask) {
        return {};
    }

    for (int i = 1; i < n; ++i) {
        uint8_t key = ctx.order[i];
        int j = i - 1;
        while (j >= 0 && rowCount[ctx.order[j]] > rowCount[key]) {
            ctx.order[j + 1] = ctx.order[j];
            --j;
        }
        ctx.order[j + 1] = key;
    }

    const std::size_t total = countDfs(0, 0u, 0u, 0u, ctx);
    if (total == 0) {
        return {};
    }

    std::vector<std::vector<int>> results;
    results.reserve(total);
    fillDfs(0, 0u, 0u, 0u, ctx, results);
    return results;
}