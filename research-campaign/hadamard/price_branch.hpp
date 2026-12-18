// OpenAI Codex. Condition on all choices of one low-width star.
namespace branching {
template<class Test>
static bool excludes(int*B,int*r,int*d,int m,bool allow[n][n],Test reject){
    unsigned rows[n]={};
    int a=-1,best=25;
    for(int i=0;i<n;i++)if(d[i]){
        for(int j=0;j<n;j++)if(allow[i][j] && d[j])rows[i]|=1u<<j;
        int k=__builtin_popcount(rows[i]);
        if(k<d[i])return true;
        int count=d[i]==3?k*(k-1)*(k-2)/6:d[i]==2?k*(k-1)/2:k;
        if(count<best){a=i;best=count;}
    }
    if(a<0)return false;
    auto fails=[&](unsigned mask){
        assert(__builtin_popcount(mask)==d[a] && !(mask&~rows[a]));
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
    };
    for(unsigned p=rows[a];p;p&=p-1){
        unsigned x=p&-p;
        if(d[a]==1){if(!fails(x))return false;continue;}
        for(unsigned q=p&(p-1);q;q&=q-1){
            unsigned y=x|(q&-q);
            if(d[a]==2){if(!fails(y))return false;continue;}
            for(unsigned t=q&(q-1);t;t&=t-1)if(!fails(y|(t&-t)))return false;
        }
    }
    return true;
}
}
