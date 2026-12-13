#include "nqueens.h"
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace {

void dfsRow(int row, int n, const uint32_t* freeMask,
            uint32_t avail, uint32_t cols, uint32_t d1, uint32_t d2,
            int* cur, std::vector<std::vector<int>>& res) {
    if (row == n - 4) {
        const uint32_t f3 = freeMask[n - 3];
        const uint32_t f2 = freeMask[n - 2];
        const uint32_t f1 = freeMask[n - 1];
        while (avail) {
            uint32_t b4 = avail & (~avail + 1u);
            avail ^= b4;
            uint32_t c3 = cols | b4;
            uint32_t d1_3 = (d1 | b4) << 1;
            uint32_t d2_3 = (d2 | b4) >> 1;
            uint32_t a3 = f3 & ~(c3 | d1_3 | d2_3);
            if (a3) {
                cur[n - 4] = __builtin_ctz(b4);
                do {
                    uint32_t b3 = a3 & (~a3 + 1u);
                    a3 ^= b3;
                    uint32_t c2 = c3 | b3;
                    uint32_t d1_2 = (d1_3 | b3) << 1;
                    uint32_t d2_2 = (d2_3 | b3) >> 1;
                    uint32_t a2 = f2 & ~(c2 | d1_2 | d2_2);
                    if (a2) {
                        cur[n - 3] = __builtin_ctz(b3);
                        do {
                            uint32_t b2 = a2 & (~a2 + 1u);
                            a2 ^= b2;
                            uint32_t a1 = f1 & ~((c2 | b2) | ((d1_2 | b2) << 1) | ((d2_2 | b2) >> 1));
                            if (a1) {
                                cur[n - 2] = __builtin_ctz(b2);
                                do {
                                    uint32_t b1 = a1 & (~a1 + 1u);
                                    a1 ^= b1;
                                    cur[n - 1] = __builtin_ctz(b1);
                                    res.emplace_back(cur, cur + n);
                                } while (a1);
                            }
                        } while (a2);
                    }
                } while (a3);
            }
        }
        return;
    }

    const uint32_t nextFree = freeMask[row + 1];
    while (avail) {
        uint32_t bit = avail & (~avail + 1u);
        avail ^= bit;
        uint32_t nc = cols | bit;
        uint32_t nd1 = (d1 | bit) << 1;
        uint32_t nd2 = (d2 | bit) >> 1;
        uint32_t nextAvail = nextFree & ~(nc | nd1 | nd2);
        if (nextAvail) {
            cur[row] = __builtin_ctz(bit);
            dfsRow(row + 1, n, freeMask, nextAvail, nc, nd1, nd2, cur, res);
        }
    }
}

void dfsRowMirror(int row, int n, const uint32_t* freeMask,
                  uint32_t avail, uint32_t cols, uint32_t d1, uint32_t d2,
                  int* cur, std::vector<std::vector<int>>& res) {
    if (row == n - 4) {
        const uint32_t f3 = freeMask[n - 3];
        const uint32_t f2 = freeMask[n - 2];
        const uint32_t f1 = freeMask[n - 1];
        const int nm1 = n - 1;
        int mir[32];
        while (avail) {
            uint32_t b4 = avail & (~avail + 1u);
            avail ^= b4;
            uint32_t c3 = cols | b4;
            uint32_t d1_3 = (d1 | b4) << 1;
            uint32_t d2_3 = (d2 | b4) >> 1;
            uint32_t a3 = f3 & ~(c3 | d1_3 | d2_3);
            if (a3) {
                cur[n - 4] = __builtin_ctz(b4);
                do {
                    uint32_t b3 = a3 & (~a3 + 1u);
                    a3 ^= b3;
                    uint32_t c2 = c3 | b3;
                    uint32_t d1_2 = (d1_3 | b3) << 1;
                    uint32_t d2_2 = (d2_3 | b3) >> 1;
                    uint32_t a2 = f2 & ~(c2 | d1_2 | d2_2);
                    if (a2) {
                        cur[n - 3] = __builtin_ctz(b3);
                        do {
                            uint32_t b2 = a2 & (~a2 + 1u);
                            a2 ^= b2;
                            uint32_t a1 = f1 & ~((c2 | b2) | ((d1_2 | b2) << 1) | ((d2_2 | b2) >> 1));
                            if (a1) {
                                cur[n - 2] = __builtin_ctz(b2);
                                do {
                                    uint32_t b1 = a1 & (~a1 + 1u);
                                    a1 ^= b1;
                                    cur[n - 1] = __builtin_ctz(b1);
                                    res.emplace_back(cur, cur + n);
                                    for (int i = 0; i < n; ++i) {
                                        mir[i] = nm1 - cur[i];
                                    }
                                    res.emplace_back(mir, mir + n);
                                } while (a1);
                            }
                        } while (a2);
                    }
                } while (a3);
            }
        }
        return;
    }

    const uint32_t nextFree = freeMask[row + 1];
    while (avail) {
        uint32_t bit = avail & (~avail + 1u);
        avail ^= bit;
        uint32_t nc = cols | bit;
        uint32_t nd1 = (d1 | bit) << 1;
        uint32_t nd2 = (d2 | bit) >> 1;
        uint32_t nextAvail = nextFree & ~(nc | nd1 | nd2);
        if (nextAvail) {
            cur[row] = __builtin_ctz(bit);
            dfsRowMirror(row + 1, n, freeMask, nextAvail, nc, nd1, nd2, cur, res);
        }
    }
}

void dfsRowFlipped(int row, int n, const uint32_t* freeMask,
                   uint32_t avail, uint32_t cols, uint32_t d1, uint32_t d2,
                   int* cur, std::vector<std::vector<int>>& res) {
    if (row == n - 4) {
        const uint32_t f3 = freeMask[n - 3];
        const uint32_t f2 = freeMask[n - 2];
        const uint32_t f1 = freeMask[n - 1];
        const int nm1 = n - 1;
        int sol[32];
        while (avail) {
            uint32_t b4 = avail & (~avail + 1u);
            avail ^= b4;
            uint32_t c3 = cols | b4;
            uint32_t d1_3 = (d1 | b4) << 1;
            uint32_t d2_3 = (d2 | b4) >> 1;
            uint32_t a3 = f3 & ~(c3 | d1_3 | d2_3);
            if (a3) {
                cur[n - 4] = __builtin_ctz(b4);
                do {
                    uint32_t b3 = a3 & (~a3 + 1u);
                    a3 ^= b3;
                    uint32_t c2 = c3 | b3;
                    uint32_t d1_2 = (d1_3 | b3) << 1;
                    uint32_t d2_2 = (d2_3 | b3) >> 1;
                    uint32_t a2 = f2 & ~(c2 | d1_2 | d2_2);
                    if (a2) {
                        cur[n - 3] = __builtin_ctz(b3);
                        do {
                            uint32_t b2 = a2 & (~a2 + 1u);
                            a2 ^= b2;
                            uint32_t a1 = f1 & ~((c2 | b2) | ((d1_2 | b2) << 1) | ((d2_2 | b2) >> 1));
                            if (a1) {
                                cur[n - 2] = __builtin_ctz(b2);
                                do {
                                    uint32_t b1 = a1 & (~a1 + 1u);
                                    a1 ^= b1;
                                    cur[n - 1] = __builtin_ctz(b1);
                                    for (int i = 0; i < n; ++i) {
                                        sol[nm1 - i] = cur[i];
                                    }
                                    res.emplace_back(sol, sol + n);
                                } while (a1);
                            }
                        } while (a2);
                    }
                } while (a3);
            }
        }
        return;
    }

    const uint32_t nextFree = freeMask[row + 1];
    while (avail) {
        uint32_t bit = avail & (~avail + 1u);
        avail ^= bit;
        uint32_t nc = cols | bit;
        uint32_t nd1 = (d1 | bit) << 1;
        uint32_t nd2 = (d2 | bit) >> 1;
        uint32_t nextAvail = nextFree & ~(nc | nd1 | nd2);
        if (nextAvail) {
            cur[row] = __builtin_ctz(bit);
            dfsRowFlipped(row + 1, n, freeMask, nextAvail, nc, nd1, nd2, cur, res);
        }
    }
}

void dfsCol(int col, int n, const uint32_t* freeMask,
            uint32_t avail, uint32_t rows, uint32_t d1, uint32_t d2,
            int* cur, std::vector<std::vector<int>>& res) {
    if (col == n - 4) {
        const uint32_t f3 = freeMask[n - 3];
        const uint32_t f2 = freeMask[n - 2];
        const uint32_t f1 = freeMask[n - 1];
        int sol[32];
        while (avail) {
            uint32_t b4 = avail & (~avail + 1u);
            avail ^= b4;
            uint32_t r3 = rows | b4;
            uint32_t d1_3 = (d1 | b4) << 1;
            uint32_t d2_3 = (d2 | b4) >> 1;
            uint32_t a3 = f3 & ~(r3 | d1_3 | d2_3);
            if (a3) {
                cur[n - 4] = __builtin_ctz(b4);
                do {
                    uint32_t b3 = a3 & (~a3 + 1u);
                    a3 ^= b3;
                    uint32_t r2 = r3 | b3;
                    uint32_t d1_2 = (d1_3 | b3) << 1;
                    uint32_t d2_2 = (d2_3 | b3) >> 1;
                    uint32_t a2 = f2 & ~(r2 | d1_2 | d2_2);
                    if (a2) {
                        cur[n - 3] = __builtin_ctz(b3);
                        do {
                            uint32_t b2 = a2 & (~a2 + 1u);
                            a2 ^= b2;
                            uint32_t a1 = f1 & ~((r2 | b2) | ((d1_2 | b2) << 1) | ((d2_2 | b2) >> 1));
                            if (a1) {
                                cur[n - 2] = __builtin_ctz(b2);
                                do {
                                    uint32_t b1 = a1 & (~a1 + 1u);
                                    a1 ^= b1;
                                    cur[n - 1] = __builtin_ctz(b1);
                                    for (int c = 0; c < n; ++c) {
                                        sol[cur[c]] = c;
                                    }
                                    res.emplace_back(sol, sol + n);
                                } while (a1);
                            }
                        } while (a2);
                    }
                } while (a3);
            }
        }
        return;
    }

    const uint32_t nextFree = freeMask[col + 1];
    while (avail) {
        uint32_t bit = avail & (~avail + 1u);
        avail ^= bit;
        uint32_t nr = rows | bit;
        uint32_t nd1 = (d1 | bit) << 1;
        uint32_t nd2 = (d2 | bit) >> 1;
        uint32_t nextAvail = nextFree & ~(nr | nd1 | nd2);
        if (nextAvail) {
            cur[col] = __builtin_ctz(bit);
            dfsCol(col + 1, n, freeMask, nextAvail, nr, nd1, nd2, cur, res);
        }
    }
}

void dfsColMirror(int col, int n, const uint32_t* freeMask,
                  uint32_t avail, uint32_t rows, uint32_t d1, uint32_t d2,
                  int* cur, std::vector<std::vector<int>>& res) {
    if (col == n - 4) {
        const uint32_t f3 = freeMask[n - 3];
        const uint32_t f2 = freeMask[n - 2];
        const uint32_t f1 = freeMask[n - 1];
        const int nm1 = n - 1;
        int sol[32];
        int mir[32];
        while (avail) {
            uint32_t b4 = avail & (~avail + 1u);
            avail ^= b4;
            uint32_t r3 = rows | b4;
            uint32_t d1_3 = (d1 | b4) << 1;
            uint32_t d2_3 = (d2 | b4) >> 1;
            uint32_t a3 = f3 & ~(r3 | d1_3 | d2_3);
            if (a3) {
                cur[n - 4] = __builtin_ctz(b4);
                do {
                    uint32_t b3 = a3 & (~a3 + 1u);
                    a3 ^= b3;
                    uint32_t r2 = r3 | b3;
                    uint32_t d1_2 = (d1_3 | b3) << 1;
                    uint32_t d2_2 = (d2_3 | b3) >> 1;
                    uint32_t a2 = f2 & ~(r2 | d1_2 | d2_2);
                    if (a2) {
                        cur[n - 3] = __builtin_ctz(b3);
                        do {
                            uint32_t b2 = a2 & (~a2 + 1u);
                            a2 ^= b2;
                            uint32_t a1 = f1 & ~((r2 | b2) | ((d1_2 | b2) << 1) | ((d2_2 | b2) >> 1));
                            if (a1) {
                                cur[n - 2] = __builtin_ctz(b2);
                                do {
                                    uint32_t b1 = a1 & (~a1 + 1u);
                                    a1 ^= b1;
                                    cur[n - 1] = __builtin_ctz(b1);
                                    for (int c = 0; c < n; ++c) {
                                        int r = cur[c];
                                        sol[r] = c;
                                        mir[nm1 - r] = c;
                                    }
                                    res.emplace_back(sol, sol + n);
                                    res.emplace_back(mir, mir + n);
                                } while (a1);
                            }
                        } while (a2);
                    }
                } while (a3);
            }
        }
        return;
    }

    const uint32_t nextFree = freeMask[col + 1];
    while (avail) {
        uint32_t bit = avail & (~avail + 1u);
        avail ^= bit;
        uint32_t nr = rows | bit;
        uint32_t nd1 = (d1 | bit) << 1;
        uint32_t nd2 = (d2 | bit) >> 1;
        uint32_t nextAvail = nextFree & ~(nr | nd1 | nd2);
        if (nextAvail) {
            cur[col] = __builtin_ctz(bit);
            dfsColMirror(col + 1, n, freeMask, nextAvail, nr, nd1, nd2, cur, res);
        }
    }
}

void dfsColFlipped(int col, int n, const uint32_t* freeMask,
                   uint32_t avail, uint32_t rows, uint32_t d1, uint32_t d2,
                   int* cur, std::vector<std::vector<int>>& res) {
    if (col == n - 4) {
        const uint32_t f3 = freeMask[n - 3];
        const uint32_t f2 = freeMask[n - 2];
        const uint32_t f1 = freeMask[n - 1];
        const int nm1 = n - 1;
        int sol[32];
        while (avail) {
            uint32_t b4 = avail & (~avail + 1u);
            avail ^= b4;
            uint32_t r3 = rows | b4;
            uint32_t d1_3 = (d1 | b4) << 1;
            uint32_t d2_3 = (d2 | b4) >> 1;
            uint32_t a3 = f3 & ~(r3 | d1_3 | d2_3);
            if (a3) {
                cur[n - 4] = __builtin_ctz(b4);
                do {
                    uint32_t b3 = a3 & (~a3 + 1u);
                    a3 ^= b3;
                    uint32_t r2 = r3 | b3;
                    uint32_t d1_2 = (d1_3 | b3) << 1;
                    uint32_t d2_2 = (d2_3 | b3) >> 1;
                    uint32_t a2 = f2 & ~(r2 | d1_2 | d2_2);
                    if (a2) {
                        cur[n - 3] = __builtin_ctz(b3);
                        do {
                            uint32_t b2 = a2 & (~a2 + 1u);
                            a2 ^= b2;
                            uint32_t a1 = f1 & ~((r2 | b2) | ((d1_2 | b2) << 1) | ((d2_2 | b2) >> 1));
                            if (a1) {
                                cur[n - 2] = __builtin_ctz(b2);
                                do {
                                    uint32_t b1 = a1 & (~a1 + 1u);
                                    a1 ^= b1;
                                    cur[n - 1] = __builtin_ctz(b1);
                                    for (int c = 0; c < n; ++c) {
                                        sol[cur[c]] = nm1 - c;
                                    }
                                    res.emplace_back(sol, sol + n);
                                } while (a1);
                            }
                        } while (a2);
                    }
                } while (a3);
            }
        }
        return;
    }

    const uint32_t nextFree = freeMask[col + 1];
    while (avail) {
        uint32_t bit = avail & (~avail + 1u);
        avail ^= bit;
        uint32_t nr = rows | bit;
        uint32_t nd1 = (d1 | bit) << 1;
        uint32_t nd2 = (d2 | bit) >> 1;
        uint32_t nextAvail = nextFree & ~(nr | nd1 | nd2);
        if (nextAvail) {
            cur[col] = __builtin_ctz(bit);
            dfsColFlipped(col + 1, n, freeMask, nextAvail, nr, nd1, nd2, cur, res);
        }
    }
}

inline bool isPalindromic(int n, const uint32_t* mask) {
    for (int i = 0; i < n; ++i) {
        uint32_t m = mask[i];
        for (int b = 0; b < (n >> 1); ++b) {
            if (((m >> b) & 1u) != ((m >> (n - 1 - b)) & 1u)) {
                return false;
            }
        }
    }
    return true;
}

inline std::size_t estimateCapacity(int n, int totalFree) {
    static constexpr uint64_t kMax[13] = {0, 1, 0, 0, 2, 10, 4, 40, 92, 352, 724, 2680, 14200};
    if (n > 12) {
        return 2048;
    }
    const int area = n * n;
    if (totalFree == area) {
        return static_cast<std::size_t>(kMax[n]);
    }
    uint64_t est = kMax[n];
    for (int i = 0; i < n; ++i) {
        est = (est * static_cast<uint64_t>(totalFree)) / static_cast<uint64_t>(area);
    }
    if (est < 16ull) {
        est = 16ull;
    }
    return static_cast<std::size_t>(est);
}

}

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
    if (n <= 0 || n > 32 || static_cast<int>(grid.size()) != n) {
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

    const uint32_t fullMask = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);
    uint32_t rowFree[32] = {0};
    uint32_t colFree[32] = {0};
    uint8_t rowCnt[32] = {0};
    uint8_t colCnt[32] = {0};
    uint32_t freeColsUnion = 0u;
    int totalFree = 0;

    for (int r = 0; r < n; ++r) {
        uint32_t rf = 0u;
        for (int c = 0; c < n; ++c) {
            if (grid[r][c] == '.') {
                rf |= (1u << c);
                colFree[c] |= (1u << r);
                ++rowCnt[r];
                ++colCnt[c];
                ++totalFree;
            }
        }
        if (rf == 0u) {
            return {};
        }
        rowFree[r] = rf;
        freeColsUnion |= rf;
    }

    if (freeColsUnion != fullMask) {
        return {};
    }

    int cur[32];
    std::vector<std::vector<int>> res;
    res.reserve(estimateCapacity(n, totalFree));

    if (n == 4) {
        const uint32_t f0 = rowFree[0], f1 = rowFree[1], f2 = rowFree[2], f3 = rowFree[3];
        uint32_t a0 = f0;
        while (a0) {
            uint32_t b0 = a0 & (~a0 + 1u);
            a0 ^= b0;
            uint32_t a1 = f1 & ~(b0 | (b0 << 1) | (b0 >> 1));
            if (a1) {
                cur[0] = __builtin_ctz(b0);
                do {
                    uint32_t b1 = a1 & (~a1 + 1u);
                    a1 ^= b1;
                    uint32_t c2 = b0 | b1;
                    uint32_t d1_2 = ((b0 << 1) | b1) << 1;
                    uint32_t d2_2 = ((b0 >> 1) | b1) >> 1;
                    uint32_t a2 = f2 & ~(c2 | d1_2 | d2_2);
                    if (a2) {
                        cur[1] = __builtin_ctz(b1);
                        do {
                            uint32_t b2 = a2 & (~a2 + 1u);
                            a2 ^= b2;
                            uint32_t a3 = f3 & ~((c2 | b2) | ((d1_2 | b2) << 1) | ((d2_2 | b2) >> 1));
                            if (a3) {
                                cur[2] = __builtin_ctz(b2);
                                do {
                                    uint32_t b3 = a3 & (~a3 + 1u);
                                    a3 ^= b3;
                                    cur[3] = __builtin_ctz(b3);
                                    res.emplace_back(cur, cur + 4);
                                } while (a3);
                            }
                        } while (a2);
                    }
                } while (a1);
            }
        }
        return res;
    }

    const bool symRow = isPalindromic(n, rowFree);
    const bool symCol = !symRow && isPalindromic(n, colFree);

    if (symRow) {
        const int half = n >> 1;
        const uint32_t m0 = rowFree[0];
        const uint32_t m1 = rowFree[1];
        uint32_t leftMask = m0 & ((1u << half) - 1u);
        while (leftMask) {
            uint32_t bit = leftMask & (~leftMask + 1u);
            leftMask ^= bit;
            uint32_t nd1 = bit << 1;
            uint32_t nd2 = bit >> 1;
            uint32_t nextAvail = m1 & ~(bit | nd1 | nd2);
            if (nextAvail) {
                cur[0] = __builtin_ctz(bit);
                dfsRowMirror(1, n, rowFree, nextAvail, bit, nd1, nd2, cur, res);
            }
        }
        if ((n & 1) && ((m0 >> half) & 1u)) {
            uint32_t bit = 1u << half;
            uint32_t nd1 = bit << 1;
            uint32_t nd2 = bit >> 1;
            uint32_t nextAvail = m1 & ~(bit | nd1 | nd2);
            if (nextAvail) {
                cur[0] = half;
                dfsRow(1, n, rowFree, nextAvail, bit, nd1, nd2, cur, res);
            }
        }
        return res;
    }

    if (symCol) {
        const int half = n >> 1;
        const uint32_t m0 = colFree[0];
        const uint32_t m1 = colFree[1];
        uint32_t leftMask = m0 & ((1u << half) - 1u);
        while (leftMask) {
            uint32_t bit = leftMask & (~leftMask + 1u);
            leftMask ^= bit;
            uint32_t nd1 = bit << 1;
            uint32_t nd2 = bit >> 1;
            uint32_t nextAvail = m1 & ~(bit | nd1 | nd2);
            if (nextAvail) {
                cur[0] = __builtin_ctz(bit);
                dfsColMirror(1, n, colFree, nextAvail, bit, nd1, nd2, cur, res);
            }
        }
        if ((n & 1) && ((m0 >> half) & 1u)) {
            uint32_t bit = 1u << half;
            uint32_t nd1 = bit << 1;
            uint32_t nd2 = bit >> 1;
            uint32_t nextAvail = m1 & ~(bit | nd1 | nd2);
            if (nextAvail) {
                cur[0] = half;
                dfsCol(1, n, colFree, nextAvail, bit, nd1, nd2, cur, res);
            }
        }
        return res;
    }

    const int sRowFwd = rowCnt[0] * 100 + rowCnt[1] * 10 + rowCnt[2];
    const int sRowRev = rowCnt[n - 1] * 100 + rowCnt[n - 2] * 10 + rowCnt[n - 3];
    const int sColFwd = colCnt[0] * 100 + colCnt[1] * 10 + colCnt[2];
    const int sColRev = colCnt[n - 1] * 100 + colCnt[n - 2] * 10 + colCnt[n - 3];

    int bestScore = sRowFwd;
    int mode = 0;
    if (sRowRev < bestScore) { bestScore = sRowRev; mode = 1; }
    if (sColFwd < bestScore) { bestScore = sColFwd; mode = 2; }
    if (sColRev < bestScore) { mode = 3; }

    if (mode == 0) {
        dfsRow(0, n, rowFree, rowFree[0], 0u, 0u, 0u, cur, res);
    } else if (mode == 1) {
        uint32_t revMask[32];
        for (int i = 0; i < n; ++i) {
            revMask[i] = rowFree[n - 1 - i];
        }
        dfsRowFlipped(0, n, revMask, revMask[0], 0u, 0u, 0u, cur, res);
    } else if (mode == 2) {
        dfsCol(0, n, colFree, colFree[0], 0u, 0u, 0u, cur, res);
    } else {
        uint32_t revMask[32];
        for (int i = 0; i < n; ++i) {
            revMask[i] = colFree[n - 1 - i];
        }
        dfsColFlipped(0, n, revMask, revMask[0], 0u, 0u, 0u, cur, res);
    }

    return res;
}