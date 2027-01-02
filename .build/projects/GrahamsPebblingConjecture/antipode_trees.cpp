// Enumerate singleton subsets outside a target and its unique antipode.
// The Python caller validates every parent edge and symmetry.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <stdexcept>
#include <vector>

using Row = std::array<int, 64>;
using Mask = std::uint64_t;

struct Census {
    int root, gap, support;
    Row depth{};
    std::array<int, 62> order;
    std::vector<Row> trees, symmetry;
    Mask stock = 0;
    Mask visits = 0, trials = 0, leaves = 0, failures = 0;

    bool occupied(int v) const { return (stock >> v) & 1; }

    int saving(const Row &parent) const {
        // Each incoming packet uses at least one distinct marked site.
        int incoming[64][64];
        Row count{};
        for (int v : order) {
            int n = count[v];
            if (!n && !occupied(v)) continue;
            int *row = incoming[v];
            if (occupied(v)) row[n++] = 64 >> depth[v];
            std::sort(row, row+n, std::greater<int>());
            int u = parent[v];
            // Two packets are paired HERE before the move to u. An odd
            // final packet is completed by a full-price purchase at v.
            for (int i = 0; i < n; i += 2)
                incoming[u][count[u]++] = row[i] + (i+1 < n ? row[i+1] : 0);
        }
        int best = 0;
        for (int i = 0; i < count[root]; ++i)
            best = std::max(best, incoming[root][i]);
        return best;
    }

    bool canonical() const {
        for (const Row &p : symmetry)
            for (auto it = order.rbegin(); it != order.rend(); ++it) {
                int v = *it;
                if (occupied(v) != occupied(p[v])) {
                    if (!occupied(v)) return false;
                    break;
                }
            }
        return true;
    }

    void search(int start, int left) {
        ++visits;
        if (!left) {
            ++leaves;
            for (const Row &tree : trees)
                if (saving(tree) >= gap) return;
            ++failures;
            if (failures <= 10000) std::cout << "residual " << stock << '\n';
            return;
        }
        for (int i = start; i + left <= 62; ++i) {
            int v = order[61-i];
            if ((64 >> depth[v]) >= gap) continue;
            ++trials;
            stock |= Mask(1) << v;
            if (canonical()) {
                bool solved = false;
                for (int k = 0; k < (left <= 2 ? 18 : 6); ++k) {
                    if (saving(trees[k]) >= gap) {
                        solved = true;
                        break;
                    }
                }
                if (!solved) search(i+1, left-1);
            }
            stock ^= Mask(1) << v;
        }
    }
};

int main() {
    std::cin.exceptions(std::ios::failbit | std::ios::badbit);
    Census c;
    int nt, ns;
    std::cin >> c.root >> c.gap >> c.support >> nt >> ns;
    if (nt < 18 || ns < 0 || c.support < 1 || c.support > 62) return 1;
    c.trees.resize(nt);
    c.symmetry.resize(ns);
    for (int &x : c.depth) std::cin >> x;
    for (int &x : c.order) std::cin >> x;
    for (auto *rows : {&c.trees, &c.symmetry})
        for (Row &p : *rows) for (int &x : p) std::cin >> x;
    c.search(0, c.support);
    std::cout << "total " << c.visits << ' ' << c.trials << ' '
              << c.leaves << ' ' << c.failures << '\n';
}
