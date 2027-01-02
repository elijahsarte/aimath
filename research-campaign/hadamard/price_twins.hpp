// OpenAI Codex. Quotient a complete neighbor choice by twin columns.
namespace twins {
struct Stars{
    unsigned prior[n]={};
    bool valid(unsigned mask)const{
        for(unsigned t=mask;t;t&=t-1)
            if(prior[__builtin_ctz(t)]&~mask)return false;
        return true;
    }
    template<class Visit>
    bool traverse(unsigned row,int need,unsigned used,Visit visit)const{
        if(!need)return visit(used);
        while(__builtin_popcount(row)>=need){
            unsigned x=row&-row;
            row-=x;
            if(!(prior[__builtin_ctz(x)]&~used) &&
                !traverse(row,need-1,used|x,visit))return false;
        }
        return true;
    }
};
template<class Test>
static bool excludes(int*B,int*r,int*d,int m,bool allow[n][n],Test reject){
    unsigned rows[n]={},earlier[n]={};
    for(int i=0;i<n;i++)if(d[i]){
        for(int j=0;j<n;j++)if(allow[i][j] && d[j])rows[i]|=1u<<j;
        for(int j=0;j<i;j++)if(d[i]==d[j] && r[i]==r[j] && B[n*i+i]==B[n*j+j]){
            unsigned mask=(1u<<i)|(1u<<j);
            if((rows[i]^rows[j])&~mask)continue;
            bool same=true;
            for(int k=0;k<n;k++)if(i!=k && j!=k && B[i*n+k]!=B[j*n+k]){
                same=false;break;
            }
            if(same)earlier[i]|=1u<<j;
        }
    }
    int a=-1,best=2048;
    Stars selected;
    for(int i=0;i<n;i++)if(d[i]){
        if(__builtin_popcount(rows[i])<d[i])return true;
        Stars stars;
        for(int j=0;j<n;j++)stars.prior[j]=earlier[j]&rows[i];
        int count=0;
        stars.traverse(rows[i],d[i],0,[&](unsigned){return ++count<best;});
        assert(count>0);
        if(count<best){a=i;best=count;selected=stars;}
    }
    assert(a>=0);
    return selected.traverse(rows[a],d[a],0,[&](unsigned mask){
        assert(selected.valid(mask) && __builtin_popcount(mask)==d[a]);
        int u[n],F[n*n];
        copy(d,d+n,u);
        copy(B,B+n*n,F);
        for(unsigned t=mask;t;t&=t-1){
            int j=__builtin_ctz(t);
            assert(F[n*a+j]==-1 && u[j]>0);
            F[n*a+j]=F[n*j+a]=3;
            u[a]--;u[j]--;
        }
        assert(!u[a]);
        return reject(F,r,u,m-d[a],allow);
    });
}
}
