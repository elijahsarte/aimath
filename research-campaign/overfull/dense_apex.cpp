// OpenAI Codex. Bounded witness search with deterministic restarts.
#include <algorithm>
#include <cassert>
#include <random>
struct Solver {
    std::mt19937 rng{234};
    int n,m,left,free[15],u[105],v[105],order[105],*word;
    bool go(int s){
        if(s==m)return true;
        if(--left<0)return false;
        int best=s,count=n+1;
        for(int a=s;a<m;a++){
            int e=order[a],k=__builtin_popcount(free[u[e]]&free[v[e]]);
            if(!k)return false;
            if(k<count){best=a;count=k;}
        }
        std::swap(order[best],order[s]);
        int e=order[s],i=u[e],j=v[e];
        for(int mask=free[i]&free[j];mask && left>0;){
            unsigned r=rng()%__builtin_popcount(mask);
            int t=mask;
            while(r--)t&=t-1;
            int c=t&-t;
            mask-=c;
            word[e]=c;
            free[i]^=c;free[j]^=c;
            if(go(s+1))return true;
            free[i]^=c;free[j]^=c;
        }
        return false;
    }
};
extern "C" int fill(int n,int *p,int m,int *edges,int *word){
    assert(0<n && n<=15 && m>=0 && m<=105);
    Solver z;
    z.n=n;z.m=m;z.word=word;
    for(int i=0,a=0;i<n;i++){
        z.free[i]=((1<<n)-1)^(((1<<p[i])-1)<<a);
        a+=p[i];
    }
    for(int i=0;i<m;i++){
        z.order[i]=i;z.u[i]=edges[2*i];z.v[i]=edges[2*i+1];
    }
    for(int k=1;k<=500;k++){
        z.left=500+10*k;
        std::shuffle(z.order,z.order+m,z.rng);
        if(z.go(0))return k;
    }
    return 0;
}
