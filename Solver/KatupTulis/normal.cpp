
#include "nqueens.h"
#include <cstdint>
#include <cstring>
#include <vector>

namespace {

constexpr size_t EXACT_SOLUTIONS[17] = {
    0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200, 73712, 365596, 2279184, 14772512
};

inline void emitOrbit(
    int n,
    const uint32_t* bitPath,
    std::vector<std::vector<int>>& hasil
) {
    const int nm1 = n - 1;
    uint8_t b0[32];
    uint8_t sym[7][32];

    for (int i = 0; i < n; ++i) {
        const uint8_t c = static_cast<uint8_t>(__builtin_ctz(bitPath[i]));
        const uint8_t mc = static_cast<uint8_t>(nm1 - c);
        const int mi = nm1 - i;
        b0[i] = c;
        sym[0][i] = mc;
        sym[1][mi] = c;
        sym[2][mi] = mc;
        sym[3][c] = static_cast<uint8_t>(mi);
        sym[4][c] = static_cast<uint8_t>(i);
        sym[5][mc] = static_cast<uint8_t>(mi);
        sym[6][mc] = static_cast<uint8_t>(i);
    }

    for (int k = 0; k < 7; ++k) {
        if (std::memcmp(sym[k], b0, n) < 0) {
            return;
        }
    }

    int tmp[32];
    for (int i = 0; i < n; ++i) {
        tmp[i] = b0[i];
    }
    hasil.emplace_back(tmp, tmp + n);

    for (int k = 0; k < 7; ++k) {
        if (std::memcmp(sym[k], b0, n) == 0) {
            continue;
        }
        bool dup = false;
        for (int j = 0; j < k; ++j) {
            if (std::memcmp(sym[k], sym[j], n) == 0) {
                dup = true;
                break;
            }
        }
        if (!dup) {
            for (int i = 0; i < n; ++i) {
                tmp[i] = sym[k][i];
            }
            hasil.emplace_back(tmp, tmp + n);
        }
    }
}

void dfs(
    int r,
    int lastInternal,
    int n,
    uint32_t cols,
    uint32_t ld,
    uint32_t rd,
    const uint32_t* rowMask,
    uint32_t* bitPath,
    std::vector<std::vector<int>>& hasil
) {
    uint32_t avail = rowMask[r] & ~(cols | ld | rd);

    if (r == lastInternal) {
        const uint32_t bottomMask = rowMask[r + 1];
        while (avail != 0u) {
            const uint32_t b1 = avail & (~avail + 1u);
            avail ^= b1;

            const uint32_t last = bottomMask & ~((cols | b1) | ((ld | b1) << 1) | ((rd | b1) >> 1));
            if (last != 0u) {
                bitPath[r] = b1;
                bitPath[r + 1] = last;
                emitOrbit(n, bitPath, hasil);
            }
        }
        return;
    }

    while (avail != 0u) {
        const uint32_t bit = avail & (~avail + 1u);
        avail ^= bit;

        bitPath[r] = bit;
        dfs(r + 1, lastInternal, n, cols | bit, (ld | bit) << 1, (rd | bit) >> 1, rowMask, bitPath, hasil);
    }
}

}

std::vector<std::vector<int>> solveNQueens(int n) {
    if (n <= 0 || n == 2 || n == 3 || n > 31) {
        return {};
    }
    if (n == 1) {
        return {{0}};
    }

    std::vector<std::vector<int>> hasil;
    if (n <= 16) {
        hasil.reserve(EXACT_SOLUTIONS[n]);
    }

    const uint32_t full = (1u << n) - 1u;
    const uint32_t edgeMask = full & ~(1u | (1u << (n - 1)));
    const int half = n >> 1;
    const int lastInternal = n - 2;

    uint32_t rowMask[32];
    uint32_t bitPath[32];

    for (int c0 = 0; c0 < half; ++c0) {
        const uint32_t b0 = 1u << c0;
        bitPath[0] = b0;

        for (int r = 1; r < n - 1; ++r) {
            rowMask[r] = (r < c0 || r > n - 1 - c0) ? edgeMask : full;
        }
        rowMask[n - 1] = ((1u << (n - 2 * c0)) - 1u) << c0;

        dfs(1, lastInternal, n, b0, b0 << 1, b0 >> 1, rowMask, bitPath, hasil);
    }

    return hasil;
}