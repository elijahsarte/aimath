// OpenAI Codex. Major graph enumeration and an independent proper-coloring check.
#include "matching_hint.cpp"
#include <cassert>
#include <vector>
#include <algorithm>
namespace {
using U=uint64_t;
using Fallback=int(*)(int,const uint8_t*,int);
struct Enumerator {
    int n=0, m=0, degree[10]{}, id[10][10]{};
    uint8_t edges[64]{}, colorings[32]{};
    U totals[5]{};
    Fallback fallback=nullptr;
    std::vector<std::array<U,45>> action;
    void record(U bits) {
        ++totals[0];
        size_t fixed=0;
        for (const auto &perm: action) {
            U x=0;
            for (U rest=bits;rest;rest&=rest-1) x|=perm[__builtin_ctzll(rest)];
            if (x<bits) return;
            fixed+=(x==bits);
        }
        assert(fixed && action.size()%fixed==0);
        int weight=static_cast<int>(action.size()/fixed);
        totals[1]+=weight;
        ++totals[2];
        int size=m;
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j)
            if((bits>>id[i][j])&1) {
                assert(size<32);
                edges[2*size]=13-n+i;
                edges[2*size+1]=13-n+j;
                ++size;
            }
        if(!propose(size,edges,colorings)) {
            ++totals[3];
            int verdict=fallback(size,edges,weight);
            assert(verdict==1 || verdict==2);
            if(verdict==2) totals[4]+=weight;
            return;
        }
        unsigned used[13]{};
        for(int i=0;i<size;++i) {
            const int u=edges[2*i],v=edges[2*i+1],color=colorings[i];
            assert(color<5 && u<v && v<13);
            unsigned b=1u<<color;
            assert(!((used[u]|used[v])&b));
            used[u]|=b;
            used[v]|=b;
        }
        for(int i=13-n;i<13;++i) assert(used[i]==31);
    }
    void visit(int i,U bits) {
        if(i==n) {record(bits);return;}
        int rem=n-i-1, need=degree[i];
        unsigned avail=0;
        for(int j=i+1;j<n;++j) if(degree[j]>rem) return;
        for(int j=i+1;j<n;++j) {
            assert(degree[j]<=rem);
            if(degree[j]==rem) {
                bits|=U(1)<<id[i][j];
                --degree[j];
                --need;
            } else if(degree[j]) avail|=1u<<j;
        }
        if(need>=0 && need<=size_of(avail)) choose(i,bits,avail,need);
        for(int j=i+1;j<n;++j) degree[j]+=(bits>>id[i][j])&1;
    }
    void choose(int i,U bits,unsigned avail,int need) {
        if(!need) {visit(i+1,bits);return;}
        while(size_of(avail)>=need) {
            int j=first(avail);
            avail&=avail-1;
            --degree[j];
            choose(i,bits|(U(1)<<id[i][j]),avail,need-1);
            ++degree[j];
        }
    }
};
}
extern "C" void classify(int n,int m,const uint8_t *edges,int order,const uint8_t *group,
                         Fallback callback,U *totals) {
    assert(6<=n && n<=9 && m>=0 && m<=32 && order>=1);
    Enumerator s;
    s.n=n; s.m=m; s.fallback=callback;
    std::copy(edges,edges+2*m,s.edges);
    int id=0;
    for(int i=0;i<n;++i) {
        s.degree[i]=5;
        for(int j=i+1;j<n;++j) s.id[i][j]=s.id[j][i]=id++;
    }
    for(int i=0;i<m;++i) {
        int u=edges[2*i],v=edges[2*i+1];
        assert(u<13-n && u<v && v<13);
        if(v>=13-n) --s.degree[v-(13-n)];
    }
    s.action.resize(order);
    for(int g=0;g<order;++g) {
        const auto *p=group+g*n;
        for(int i=0;i<n;++i) {
            assert(p[i]<n && s.degree[i]==s.degree[p[i]]);
            for(int j=i+1;j<n;++j)
                s.action[g][s.id[i][j]]=U(1)<<s.id[p[i]][p[j]];
        }
    }
    s.visit(0,0);
    std::copy(s.totals,s.totals+5,totals);
}
