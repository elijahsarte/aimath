// OpenAI Codex. Return the first modulus witnessing a nonsquare determinant.
#include <algorithm>
constexpr int n=23;
static int det(const int *edge,int p){
    int a[n][n];
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        a[i][j]=(i==j?23:p-1);
    for(int k=0;k<30;k++){
        int i=edge[2*k],j=edge[2*k+1];
        a[i][j]=a[j][i]=3;
    }
    int d=1;
    for(int i=0;i<n;i++){
        int k=i;
        while(k<n && a[k][i]==0)k++;
        if(k==n)return 0;
        if(k!=i){
            std::swap(a[k],a[i]);
            d=p-d;
        }
        int inv=1;
        while(inv*a[i][i]%p!=1)inv++;
        d=d*a[i][i]%p;
        for(int j=i+1;j<n;j++)if(a[j][i]){
            int m=p-(inv*a[j][i]%p);
            for(int r=i+1;r<n;r++)a[j][r]=(a[j][r]+m*a[i][r])%p;
        }
    }
    return d;
}
extern "C" int witness(const int *edge){
    for(int p:{101,103,107,109,113,127,131,137,139,149,151,157}){
        int d=det(edge,p);
        bool square=false;
        for(int i=0;i<=p/2;i++)if(i*i%p==d){square=true;break;}
        if(!square)return 1000*p+d;
    }
    return 0;
}
