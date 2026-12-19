// OpenAI Codex. Complete the ordinary degree-three vertices under a cycle budget.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include "price_residues.cpp"
using namespace std;
struct Search {
    int adj[n],d[n],limit;
    int edges[60];
    long long *counts;
    void (*save)(const int *);
    void step(int m,int t,int four){
        ++counts[0];
        if(four>limit || t>5)return;
        if(m==30){
            if(t!=5)return;
            ++counts[1];
            if(!witness(edges)){
                ++counts[2];
                save(edges);
            }
            return;
        }
        int i=-1,active=0;
        for(int j=8;j<n;j++)if(d[j]){
            active|=1<<j;
            if(i==-1 || d[j]<d[i])i=j;
        }
        assert(i>=0);
        // Each extra triangle needs two new incidences at each vertex,
        // except for overlaps charged to pairs of triangles on one edge.
        int avail=4*limit;
        for(int j=0;j<n;j++){
            int k=d[j];
            for(int a=adj[j]&(d[j]?~0:active);a;a&=a-1)
                if(!(adj[j]&adj[__builtin_ctz(a)]))k++;
            avail+=k/2;
        }
        if(avail<3*(5-t))return;
        choose(i,active&~adj[i]&~(1<<i),m,t,four);
    }
    void choose(int i,int mask,int m,int t,int four){
        if(d[i]==0){step(m,t,four);return;}
        if(__builtin_popcount(mask)<d[i])return;
        int skipped=0;
        while(mask){
            int j=__builtin_ctz(mask);
            mask&=mask-1;
            if(skipped>>j&1)continue;
            for(int a=mask;a;a&=a-1){
                int k=__builtin_ctz(a);
                if(adj[k]==adj[j]){
                    assert(d[k]==d[j]);
                    skipped|=1<<k;
                }
            }
            int f=four;
            for(int a=adj[i];a;a&=a-1)f+=__builtin_popcount(adj[__builtin_ctz(a)]&adj[j]);
            if(f>limit)continue;
            int nt=t+__builtin_popcount(adj[i]&adj[j]);
            if(nt>5)continue;
            edges[2*m]=i;edges[2*m+1]=j;
            d[i]--;d[j]--;adj[i]|=1<<j;adj[j]|=1<<i;
            choose(i,mask,m+1,nt,f);
            d[i]++;d[j]++;adj[i]^=1<<j;adj[j]^=1<<i;
        }
    }
};
extern "C" void search(const int *adj,const int *d,int limit,long long *counts,void (*save)(const int *)){
    Search s{};
    s.save=save;s.counts=counts;s.limit=limit;
    int m=0,t=0,f=0;
    for(int i=0;i<n;i++){
        s.adj[i]=adj[i];s.d[i]=d[i];
        assert(i>=8?__builtin_popcount(adj[i])+d[i]==3:d[i]==0);
        for(int j=0;j<i;j++){
            int b=__builtin_popcount(adj[i]&adj[j]);
            f+=b*(b-1)/2;
            if(adj[i]>>j&1){
                t+=b;
                s.edges[2*m]=i;s.edges[2*m+1]=j;m++;
            }
        }
    }
    assert(t%3==0 && f%2==0);
    s.step(m,t/3,f/2);
}
