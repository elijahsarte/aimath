// OpenAI Codex. Exact local star budgets for the inverse Gram residual.
#include <vector>
namespace star{
struct Option{unsigned mask;X cost;};

struct Search{
    vector<Option> options[n];
    X minimum[n];
    unsigned must[n]={},may[n]={};
    bool impossible(X budget){
        for(bool changed=true;changed;){
            changed=false;
            X base=0;
            for(int i=0;i<n;i++){
                if(options[i].empty())return true;
                minimum[i]=options[i].front().cost;
                for(auto o:options[i])minimum[i]=min(minimum[i],o.cost);
                base+=minimum[i];
            }
            if(base>budget)return true;
            unsigned need[n]={},allow[n]={};
            for(int i=0;i<n;i++){
                unsigned req=(1u<<n)-1,any=0;
                int kept=0;
                for(auto o:options[i]){
                    if(o.cost-minimum[i]>budget-base)continue;
                    req&=o.mask;
                    any|=o.mask;
                    options[i][kept++]=o;
                }
                if(!kept)return true;
                options[i].resize(kept);
                for(int j=0;j<n;j++){
                    if((req>>j)&1)need[j]|=1u<<i;
                    if((any>>j)&1)allow[j]|=1u<<i;
                }
            }
            for(int i=0;i<n;i++){
                if(must[i]==need[i] && may[i]==allow[i])continue;
                must[i]=need[i];may[i]=allow[i];
                int kept=0;
                for(auto o:options[i]){
                    if((o.mask&~allow[i]) || (need[i]&~o.mask))continue;
                    options[i][kept++]=o;
                }
                if(!kept)return true;
                if(kept<int(options[i].size()))changed=true;
                options[i].resize(kept);
            }
        }
        return false;
    }
};

static bool excludes(I A[n][n],int*r,int*d,int m,I*z,X score,bool adj[n][n]){
    I e[n],lambda=0;
    for(int i=0;i<n;i++){
        I row=0;
        e[i]=-m*S*r[i];
        for(int j=0;j<n;j++){
            e[i]+=A[i][j]*z[j];
            row+=A[i][j]+m;
            assert(A[i][j]>=-m);
        }
        lambda=max(lambda,row/m);
        assert(row%m==0);
    }
    assert(lambda>=24 && lambda<=128);
    X budget=m*lambda*score;
    auto cost=[&](int i,unsigned mask){
        I err=e[i];
        X loss=0;
        while(mask){
            int j=__builtin_ctz(mask);
            mask&=mask-1;
            I diff=m*(z[i]-z[j]);
            err-=4*diff;
            loss+=sq(diff);
        }
        return 2*lambda*loss+sq(err);
    };
    X total=0;
    for(int i=0;i<n;i++){
        unsigned mask=0;
        for(int j=0;j<n;j++)if(adj && adj[i][j])mask|=1u<<j;
        total+=cost(i,mask);
    }
    if(adj && total<=budget)return false;
    Search test;
    for(int i=0;i<n;i++){
        auto add=[&](unsigned mask){
            X value=cost(i,mask);
            if(value<=budget)test.options[i].push_back({mask,value});
        };
        if(!d[i]){add(0);continue;}
        for(int j=0;j<n;j++)if(d[j] && j!=i){
            unsigned a=1u<<j;
            if(d[i]==1){add(a);continue;}
            for(int k=0;k<j;k++)if(d[k] && k!=i){
                unsigned b=a|(1u<<k);
                if(d[i]==2){add(b);continue;}
                assert(d[i]==3);
                for(int h=0;h<k;h++)if(d[h] && h!=i)add(b|(1u<<h));
            }
        }
        if(test.options[i].empty())return true;
    }
    return test.impossible(budget);
}
}
