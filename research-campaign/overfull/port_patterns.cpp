// OpenAI Codex. Construct and recheck internal extensions of all port partitions.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
using namespace std;
struct Edge { int u,v; };
struct Shore {
    int n;
    Edge e[15];
    int word[15],freeMask[7];
    bool extend(int left){
        if(!left)return true;
        int best=0,choices=0,count=6;
        for(int r=left;r;r&=r-1){
            int i=__builtin_ctz(r);
            int m=freeMask[e[i].u]&freeMask[e[i].v];
            int k=__builtin_popcount(m);
            if(!k)return false;
            if(k<count){count=k;best=i;choices=m;}
        }
        Edge b=e[best];
        for(int r=choices;r;r&=r-1){
            int color=r&-r;
            freeMask[b.u]^=color;freeMask[b.v]^=color;
            word[best]=color;
            if(extend(left^(1<<best)))return true;
            freeMask[b.u]^=color;freeMask[b.v]^=color;
        }
        return false;
    }
    bool solve(int c,const int *v,const int *colors){
        int check[7]={};
        for(int i=0;i<c;i++){
            int x=1<<colors[i];
            if(check[v[i]]&x)return false;
            check[v[i]]|=x;
        }
        for(int i=0;i<7;i++)freeMask[i]=31^check[i];
        if(!extend((1<<n)-1))return false;
        for(int i=0;i<n;i++){
            int a=e[i].u,b=e[i].v,x=word[i];
            assert(x>0 && x<32 && !(x&(x-1)));
            assert(!((check[a]|check[b])&x));
            check[a]|=x;check[b]|=x;
        }
        return true;
    }
};
extern "C" uint64_t patterns(int n,const int *edges,int c,const int *v,int size,const int *rows){
    assert(n>=0 && n<=14 && c>=2 && c<=5 && size<=52);
    Shore s;
    s.n=n;
    for(int i=0;i<n;i++)s.e[i]={edges[2*i],edges[2*i+1]};
    uint64_t result=0;
    for(int k=0;k<size;k++)if(s.solve(c,v,rows+c*k))result|=uint64_t(1)<<k;
    return result;
}
