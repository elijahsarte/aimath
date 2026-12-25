// Labeled simple graphs. Columns count diameter at most two, TwoWays
// everywhere, ExteriorTest everywhere, and ExteriorTest at target zero.
#include <array>
#include <cstdint>
#include <iostream>
#include <bit>
using Mask = unsigned;
using Graph = std::array<Mask, 7>;

int classify(const Graph& g, Mask full, int t) {
    const Mask far = full ^ (g[t] | (1u << t));
    Mask forced = 0;
    for (Mask u = far; u; u &= u-1) {
        Mask ways = g[t] & g[std::countr_zero(u)];
        if (!ways) return 0;
        if (std::has_single_bit(ways)) forced |= ways;
    }
    if (!forced) return 3;
    const Mask keep = g[t] & ~forced;
    Mask safe = 0;
    for (Mask u = far; u; u &= u-1) {
        int i = std::countr_zero(u);
        if (std::popcount(g[i] & keep) >= 2) safe |= 1u << i;
    }
    for (Mask u = far; u; u &= u-1)
        if (!(g[std::countr_zero(u)] & (keep | safe))) return 1;
    return 2;
}

int main() {
    for (int n = 1; n <= 7; ++n) {
        std::uint64_t diameter = 0, two = 0, exterior = 0, rooted = 0;
        const Mask limit = 1u << (n*(n-1)/2);
        for (Mask code = 0; code < limit; ++code) {
            Graph g{};
            int k = 0;
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < i; ++j, ++k)
                    if ((code >> k) & 1u) {
                        g[i] |= 1u << j;
                        g[j] |= 1u << i;
                    }
            int grade = 3;
            for (int t = 0; t < n && grade; ++t) {
                int at = classify(g, (1u << n)-1, t);
                if (!t && at >= 2) ++rooted;
                grade = std::min(grade, at);
            }
            diameter += grade >= 1;
            exterior += grade >= 2;
            two += grade >= 3;
        }
        std::cout << n << ' ' << diameter << ' ' << two << ' ' << exterior << ' ' << rooted << '\n';
    }
}
