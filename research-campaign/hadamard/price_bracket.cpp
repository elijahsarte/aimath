// OpenAI Codex. Integer lower and upper Schur bounds, no floating point.
#include <cstdint>
using I=std::int64_t;
using W=__int128;
constexpr int N=23;
constexpr I limit=I(1)<<60;
static int test(const int *d, const int *edge, int n, int t, int sign){
    I a[N][N]={};
    I m=n==30?1:30-n;
    for(int i=0;i<N;i++){
        for(int j=0;j<=i;j++)
            a[i][j]=4000000LL*d[i]*d[j]-1000000*m;
        a[i][i]+=m*(24000000LL-t-4000000LL*d[i]);
    }
    for(int k=0;k<n;k++){
        int i=edge[2*k],j=edge[2*k+1];
        if(i<j){int tmp=i;i=j;j=tmp;}
        a[i][j]+=4000000*m;
    }
    for(int i=0;i<N;i++) for(int j=0;j<=i;j++)
        a[i][j]*=I(1)<<25;
    for(int k=0;k<N;k++){
        I pivot=a[k][k];
        if(pivot<=0)return sign>0?-1:0;
        for(int i=k+1;i<N;i++)for(int j=k+1;j<=i;j++){
            W z=W(a[i][j])-W(a[i][k])*a[j][k]/pivot;
            if(i==j)z+=sign*(N-k-1);
            if(z<=-limit || z>=limit)return 0;
            a[i][j]=I(z);
        }
    }
    return sign<0?1:0;
}
extern "C" int bracket(const int *d,const int *edge,int n,int t){
    if(n<0||n>30||t<0||t>24000000)return 0;
    for(int i=0;i<N;i++)if(d[i]<0||d[i]>4)return 0;
    for(int k=0;k<2*n;k++)if(edge[k]<0||edge[k]>=N)return 0;
    int lower=test(d,edge,n,t,-1);
    return lower?lower:test(d,edge,n,t,1);
}
