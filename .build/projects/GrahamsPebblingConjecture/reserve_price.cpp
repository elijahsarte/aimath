// Compute exact source costs indexed by the set of singleton leaves.
// All terms are capped at 65. The independent inequalities below certify
// lower bounds without assuming that the optimizer found a shortest path.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int N = 64, K = 13, INF = 65;
using Row = std::array<int, N>;
constexpr int masks = 1 << K;
Row cost[masks], split[masks], origin[masks];
std::vector<int> edges[N];
int source, target;
std::array<int, K> marks;

void emit(int s, int v) {
    if ((!s && v == source) || origin[s][v] == -1) return;
    int u = origin[s][v], a = split[s][v];
    emit(a, u);
    emit(s ^ a, u);
    std::cout << ' ' << 64*u + v;
}

void compute(int s) {
    cost[s].fill(INF);
    origin[s].fill(-1);
    if (!s) cost[s][source] = 1;
    else if (!(s & (s-1))) cost[s][marks[__builtin_ctz(s)]] = 0;
    // Both subtrees use nonempty disjoint sets of marks.
    Row best, part{};
    best.fill(INF);
    for (int a = (s-1)&s; a > s/2; a = (a-1)&s) {
        for (int u = 0; u < N; ++u) {
            int candidate = cost[a][u] + cost[s^a][u];
            if (candidate < best[u]) best[u] = candidate, part[u] = a;
        }
    }
    for (int u = 0; u < N; ++u) {
        for (int v : edges[u]) {
            if (best[u] < cost[s][v]) {
                cost[s][v] = best[u];
                origin[s][v] = u;
                split[s][v] = part[u];
            }
        }
    }
    // Move along an edge using a second packet paid entirely by the source.
    bool changed = true;
    while (changed) {
        changed = false;
        for (int u = 0; u < N; ++u) {
            for (int v : edges[u]) {
                int candidate = cost[s][u] + cost[0][u];
                if (candidate < cost[s][v]) {
                    cost[s][v] = candidate;
                    origin[s][v] = u;
                    split[s][v] = 0;
                    changed = true;
                }
            }
        }
    }
}

int main() {
    std::cin.exceptions(std::ios::failbit | std::ios::badbit);
    auto vertex = []() {
        int v;
        std::cin >> v;
        if (v < 0 || v >= N) throw std::invalid_argument("vertex");
        return v;
    };
    source = vertex();
    target = vertex();
    for (int &v : marks) v = vertex();
    for (auto &row : edges) {
        int size;
        std::cin >> size;
        if (size < 0 || size >= N) return 1;
        while (size--) row.push_back(vertex());
    }
    for (int s = 0; s < masks; ++s) compute(s);

    // Check unit costs, then every ordered split, including empty sides.
    if (cost[0][source] != 1) return 2;
    for (int i = 0; i < K; ++i)
        if (cost[1<<i][marks[i]] != 0) return 3;
    int optimum = 0, coverage = 0;
    for (int s = 0; s < masks; ++s) {
        Row largest{};
        for (int u = 0; u < N; ++u)
            for (int v : edges[u])
                largest[u] = std::max(largest[u], cost[s][v]);
        for (int a = s; ; a = (a-1)&s) {
            ++coverage;
            for (int u = 0; u < N; ++u)
                if (largest[u] > cost[a][u]+cost[s-a][u]) return 4;
            if (!a) break;
        }
        if (cost[s][target] < cost[optimum][target]) optimum = s;
    }
    if (cost[optimum][target] >= INF) return 5;
    std::cout << coverage << ' ' << cost[optimum][target];
    emit(optimum, target);
    std::cout << '\n';
}
