#include "nqueens.h"
#include <cstdint>
#include <utility>
#include <vector>

using namespace std;

namespace {

void cariRinganMRV(
    int sisa,
    int n,
    uint32_t batas,
    uint32_t kolom,
    uint64_t diag1,
    uint64_t diag2,
    int8_t* emptyRows,
    int8_t* papan,
    vector<vector<int>>& hasil
) {
    if (sisa == 0) {
        vector<int> barisSolusi;
        barisSolusi.reserve(static_cast<size_t>(n));
        for (int i = 0; i < n; ++i) {
            barisSolusi.push_back(static_cast<int>(papan[i]));
        }
        hasil.push_back(move(barisSolusi));
        return;
    }

    int bestIdx = 0;
    int bestCount = 32;
    uint32_t bestAvail = 0u;

    for (int i = 0; i < sisa; ++i) {
        int r = static_cast<int>(emptyRows[i]);
        uint32_t d1Mask = static_cast<uint32_t>((diag1 >> r) & batas);
        uint32_t d2Mask = static_cast<uint32_t>((diag2 >> (n - 1 - r)) & batas);
        uint32_t avail = batas & ~(kolom | d1Mask | d2Mask);

        if (avail == 0u) {
            return;
        }

        int cnt = __builtin_popcount(avail);
        if (cnt < bestCount) {
            bestCount = cnt;
            bestIdx = i;
            bestAvail = avail;
            if (cnt == 1) {
                break;
            }
        }
    }

    int8_t rVal = emptyRows[bestIdx];
    int r = static_cast<int>(rVal);
    int8_t tailRow = emptyRows[sisa - 1];
    emptyRows[bestIdx] = tailRow;

    while (bestAvail != 0u) {
        uint32_t bit = bestAvail & (~bestAvail + 1u);
        bestAvail ^= bit;

        int c = __builtin_ctz(bit);
        papan[r] = static_cast<int8_t>(c);

        cariRinganMRV(
            sisa - 1,
            n,
            batas,
            kolom | bit,
            diag1 | (1ULL << (r + c)),
            diag2 | (1ULL << ((n - 1 - r) + c)),
            emptyRows,
            papan,
            hasil
        );
    }

    emptyRows[sisa - 1] = tailRow;
    emptyRows[bestIdx] = rVal;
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

    int8_t papan[32];
    for (int i = 0; i < n; ++i) {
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
            if (static_cast<int>(papan[r]) != c) {
                return hasil;
            }
            continue;
        }

        uint32_t cb = 1u << c;
        uint64_t d1Bit = 1ULL << (r + c);
        uint64_t d2Bit = 1ULL << ((n - 1 - r) + c);

        if ((kolom & cb) || (diag1 & d1Bit) || (diag2 & d2Bit)) {
            return hasil;
        }

        papan[r] = static_cast<int8_t>(c);
        kolom |= cb;
        diag1 |= d1Bit;
        diag2 |= d2Bit;
    }

    int8_t emptyRows[32];
    int sisa = 0;
    for (int r = 0; r < n; ++r) {
        if (papan[r] == -1) {
            emptyRows[sisa++] = static_cast<int8_t>(r);
        }
    }

    cariRinganMRV(
        sisa,
        n,
        (1u << n) - 1u,
        kolom,
        diag1,
        diag2,
        emptyRows,
        papan,
        hasil
    );

    return hasil;
}