#include "nqueens.h"
#include <cstdint>
#include <utility>
#include <vector>

using namespace std;

namespace {

void cariKilatMRV(
    uint32_t sisa,
    uint32_t n,
    uint32_t batas,
    uint32_t kolom,
    uint64_t diag1,
    uint64_t diag2,
    uint32_t* emptyRows,
    int* papan,
    vector<vector<int>>& hasil
) {
    if (sisa == 0u) {
        hasil.emplace_back(papan, papan + n);
        return;
    }

    uint32_t bestIdx = 0u;
    uint32_t bestCount = 32u;
    uint32_t bestAvail = 0u;
    uint32_t nMin1 = n - 1u;

    for (uint32_t i = 0u; i < sisa; ++i) {
        uint32_t r = emptyRows[i];
        uint32_t d1 = static_cast<uint32_t>(diag1 >> r);
        uint32_t d2 = static_cast<uint32_t>(diag2 >> (nMin1 - r));
        uint32_t avail = batas & ~(kolom | d1 | d2);

        if (avail == 0u) {
            return;
        }

        if ((avail & (avail - 1u)) == 0u) {
            bestIdx = i;
            bestAvail = avail;
            break;
        }

        uint32_t cnt = static_cast<uint32_t>(__builtin_popcount(avail));
        if (cnt < bestCount) {
            bestCount = cnt;
            bestIdx = i;
            bestAvail = avail;
        }
    }

    uint32_t r = emptyRows[bestIdx];
    uint32_t lastIdx = sisa - 1u;
    uint32_t tail = emptyRows[lastIdx];
    emptyRows[bestIdx] = tail;
    uint32_t invR = nMin1 - r;

    while (bestAvail != 0u) {
        uint32_t bit = bestAvail & (~bestAvail + 1u);
        bestAvail ^= bit;

        uint32_t c = static_cast<uint32_t>(__builtin_ctz(bit));
        papan[r] = static_cast<int>(c);

        cariKilatMRV(
            lastIdx,
            n,
            batas,
            kolom | bit,
            diag1 | (1ULL << (r + c)),
            diag2 | (1ULL << (invR + c)),
            emptyRows,
            papan,
            hasil
        );
    }

    emptyRows[lastIdx] = tail;
    emptyRows[bestIdx] = r;
}

}

vector<vector<int>> solvePreplaced(
    int n,
    const vector<pair<int, int>>& preplaced
) {
    vector<vector<int>> hasil;

    if (n < 1 || n > 31 || preplaced.size() > static_cast<size_t>(n)) {
        return hasil;
    }

    uint32_t un = static_cast<uint32_t>(n);
    int papan[32];
    for (uint32_t i = 0u; i < un; ++i) {
        papan[i] = -1;
    }

    uint32_t kolom = 0u;
    uint64_t diag1 = 0ULL;
    uint64_t diag2 = 0ULL;

    for (const auto& p : preplaced) {
        int r = p.first;
        int c = p.second;

        if (r < 0 || r >= n || c < 0 || c >= n) {
            return hasil;
        }

        if (papan[r] != -1) {
            if (papan[r] != c) {
                return hasil;
            }
            continue;
        }

        uint32_t ur = static_cast<uint32_t>(r);
        uint32_t uc = static_cast<uint32_t>(c);
        uint32_t cb = 1u << uc;
        uint64_t d1Bit = 1ULL << (ur + uc);
        uint64_t d2Bit = 1ULL << ((un - 1u - ur) + uc);

        if ((kolom & cb) || (diag1 & d1Bit) || (diag2 & d2Bit)) {
            return hasil;
        }

        papan[ur] = c;
        kolom |= cb;
        diag1 |= d1Bit;
        diag2 |= d2Bit;
    }

    uint32_t emptyRows[32];
    uint32_t sisa = 0u;
    for (uint32_t r = 0u; r < un; ++r) {
        if (papan[r] == -1) {
            emptyRows[sisa++] = r;
        }
    }

    cariKilatMRV(
        sisa,
        un,
        (1u << un) - 1u,
        kolom,
        diag1,
        diag2,
        emptyRows,
        papan,
        hasil
    );

    return hasil;
}