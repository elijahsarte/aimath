// OpenAI Codex. Bounded proposal generator for the 13-vertex quintic replay.
// Every returned coloring must be checked independently by the caller.
#include <algorithm>
#include <array>
#include <cstdint>
namespace {
using Mask = unsigned;
int size_of(Mask x) { return __builtin_popcount(x); }
int first(Mask x) { return __builtin_ctz(x); }
struct Search {
    Mask adj[13]{};
    int edge[13][13]{};
    uint8_t *color;
    int calls = 0;
    bool solve(int q, int edges) {
        if (!edges) return true;
        if (!q || ++calls > 3000) return false;
        Mask active = 0, mandatory = 0;
        for (int i=0; i<13; ++i) {
            int d = size_of(adj[i]);
            if (d>q) return false;
            if (d==q) mandatory |= 1u<<i;
            if (d) active |= 1u<<i;
        }
        const int target = (edges+q-1)/q;
        return choose(q,edges,target,active,mandatory);
    }
    bool choose(int q,int edges,int left,Mask available,Mask need) {
        if (++calls>3000 || size_of(available)<2*left || size_of(need)>2*left) return false;
        if (!left) return solve(q-1,edges-(edges+q-1)/q);
        int u=-1, best=14;
        for (Mask pool=need?need:available; pool; pool &= pool-1) {
            int i=first(pool), n=size_of(adj[i]&available);
            if (!n && need) return false;
            if (n && n<best) { u=i; best=n; }
        }
        if (u<0) return false;
        Mask bit=1u<<u, opts=adj[u]&available;
        for (int phase=0; phase<2; ++phase) {
            Mask choices=opts & (phase?~need:need);
            while (choices && calls<=3000) {
                int v=first(choices);
                Mask b=1u<<v;
                choices ^= b;
                adj[u]^=b; adj[v]^=bit;
                bool ok=choose(q,edges,left-1,available&~(bit|b),need&~(bit|b));
                adj[u]^=b; adj[v]^=bit;
                if (ok) {color[edge[u][v]]=q-1; return true;}
            }
        }
        return !need && choose(q,edges,left,available^bit,0);
    }
};
}
extern "C" int propose(int m,const uint8_t *ends,uint8_t *colors) {
    if (m<0 || m>32) return 0;
    Search s;
    s.color=colors;
    for (int i=0;i<m;++i) {
        int a=ends[2*i], b=ends[2*i+1];
        if (a>=13 || b>=13 || a==b || (s.adj[a]>>b&1)) return 0;
        s.edge[a][b]=s.edge[b][a]=i;
        s.adj[a]|=1u<<b; s.adj[b]|=1u<<a;
    }
    return s.solve(5,m);
}
