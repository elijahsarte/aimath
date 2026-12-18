// OpenAI Codex. Nested star tests with conservative exhaustion limits.
namespace recursive_price {
static bool nonsingular(int*B,int*r){
    // Division-free elimination in Z/(2^31-1). A zero pivot is inconclusive.
    constexpr unsigned long long p=2147483647;
    unsigned long long a[n][n];
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        assert(abs(B[i*n+j])<=24 && abs(r[i])<=7);
        int z=23*B[i*n+j]-r[i]*r[j];
        a[i][j]=(p+z)%p;
    }
    for(int k=0;k<n;k++){
        if(!a[k][k])return false;
        for(int i=k+1;i<n;i++)for(int j=k+1;j<=i;j++)
            a[i][j]=(a[i][j]*a[k][k]+p*p-a[i][k]*a[j][k])%p;
    }
    return true;
}
template<class Reject>
bool excludes(int*B,int*r,int*d,int m,bool allow[n][n],int &credit,Reject test){
    if(!credit)return false;
    --credit;
    if(m==0)return nonsingular(B,r);
    auto reject=[&](int*F,int*c,int*u,int left,bool supportMask[n][n]){
        if(!credit)return false;
        if(!left)return excludes(F,c,u,left,supportMask,credit,test);
        if(!support::possible(supportMask,u) || test(F,c,u,left,supportMask)){
            --credit;
            return true;
        }
        return excludes(F,c,u,left,supportMask,credit,test);
    };
    return branching::excludes(B,r,d,m,allow,reject);
}
}
