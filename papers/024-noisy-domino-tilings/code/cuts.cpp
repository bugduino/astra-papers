// Exhaust every balanced edge coloring of the 4 x 4 square, modulo swapping colors.
// Vertex id = 4*y + x. Edge ids visit vertices in this order, right then down.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask = uint32_t;
vector<Mask> edges, matchings;
void generate(Mask free_vertices, Mask used) {
    if (!free_vertices) { matchings.push_back(used); return; }
    Mask first = free_vertices & -free_vertices;
    for (unsigned i = 0; i < edges.size(); ++i) {
        Mask pair = edges[i];
        if ((first & pair) && (free_vertices & pair) == pair)
            generate(free_vertices ^ pair, used | (1u << i));
    }
}
int main() {
    for (unsigned v = 0; v < 16; ++v) {
        if (v % 4 < 3) edges.push_back(3u << v);
        if (v < 12) edges.push_back(17u << v);
    }
    generate(65535,0);
    assert(edges.size() == 24 && matchings.size() == 36);
    // For each half of a coloring and each matching, tabulate covered A vertices.
    static uint16_t lo[4096][36], hi[4096][36];
    for (Mask a = 0; a < 4096; ++a)
        for (int j = 0; j < 36; ++j)
            for (int i = 0; i < 12; ++i) {
                if (a & matchings[j] & (1u << i)) lo[a][j] |= edges[i];
                if ((a << 12) & matchings[j] & (1u << (i+12))) hi[a][j] |= edges[i+12];
            }
    array<int,13> tested{}, best{}, multiplicity{};
    array<Mask,13> witness{}, pattern{};
    array<unsigned char,65536> counts{};
    for (Mask a = 0; a < (1u << 24); ++a) {
        int k = __builtin_popcount(a);
        if (k < 8 || k > 12 || (k == 12 && (a & 1))) continue;
        ++tested[k];
        int peak = 0;
        Mask arg = 0;
        uint16_t signatures[36];
        for (int j = 0; j < 36; ++j) {
            Mask s = lo[a & 4095][j] | hi[a >> 12][j];
            signatures[j] = s;
            if (++counts[s] > peak) { peak = counts[s]; arg = s; }
        }
        for (auto s: signatures) counts[s] = 0;
        if (peak > best[k]) {
            best[k] = peak; multiplicity[k] = 0;
            witness[k] = a; pattern[k] = arg;
        }
        if (peak == best[k]) ++multiplicity[k];
    }
    cout << "4x4 grid: " << matchings.size() << " matchings, cuts modulo complement\n";
    cout << "|A| cuts max_count attaining_cuts A_mask covered_vertices_mask\n";
    for (int k = 8; k <= 12; ++k) {
        int checked = 0;
        for (auto matching: matchings) {
            Mask covered = 0;
            for (int i=0; i<24; ++i)
                if (witness[k] & matching & (1u<<i)) covered |= edges[i];
            checked += (covered == pattern[k]);
        }
        assert(checked == best[k]);
        cout << k << ' ' << tested[k] << ' ' << best[k] << ' '
             << multiplicity[k] << " 0x" << hex << witness[k]
             << " 0x" << pattern[k] << dec << '\n';
    }
}
