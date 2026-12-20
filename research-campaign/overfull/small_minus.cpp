// OpenAI Codex. Reuse the deterministic witness finder at k=n-1.
#include "dense_apex.cpp"

extern "C" int color_shore(int n, int *p, int m, int *edges, int *word) {
    assert(1 <= n && n <= 8 && 0 <= m && m <= n*(n-1)/2);
    Solver z;
    z.n = n-1;
    z.m = m;
    z.word = word;
    for (int i=0, a=0; i<n; ++i) {
        assert(p[i] >= 0 && a+p[i] <= n-1);
        z.free[i] = ((1<<(n-1))-1) ^ (((1<<p[i])-1)<<a);
        a += p[i];
    }
    for (int i=0; i<m; ++i) {
        z.order[i] = i;
        z.u[i] = edges[2*i];
        z.v[i] = edges[2*i+1];
        assert(0 <= z.u[i] && z.u[i] < z.v[i] && z.v[i] < n);
    }
    for (int trial=1; trial<=500; ++trial) {
        z.left = 200+10*trial;
        std::shuffle(z.order,z.order+m,z.rng);
        if (z.go(0)) return trial;
    }
    return 0;
}
