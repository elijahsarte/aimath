// OpenAI Codex. Amplify the active contrast in the upper residual price.
#include "pair_price.cpp"
#ifdef PRICE_PLANE
#include "price_plane.hpp"
#endif

extern "C" int amplify(int* B,int* r,int* d){
    int earlier=deep(B,r,d);
    if(earlier)return earlier;
    int m=0,h=0;
    for(int i=0;i<n;i++){
        m+=d[i];
        h+=(d[i]>0);
    }
    assert(m>0 && m<=60 && m%2==0 && h>=2);
    m/=2;
    I A[n][n];
    double g[n][n+1];
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++){
            A[i][j]=m*(B[i*n+j]+4*d[i]*(i==j));
            g[i][j]=A[i][j];
        }
        g[i][n]=S*m*r[i];
    }
    for(int k=0;k<n;k++){
        assert(g[k][k]>0);
        for(int i=k+1;i<n;i++){
            double t=g[i][k]/g[k][k];
            for(int j=k+1;j<=n;j++)g[i][j]-=t*g[k][j];
        }
    }
    I q[n],v[n],total=0;
    for(int i=n-1;i>=0;i--){
        double x=g[i][n];
        for(int j=i+1;j<n;j++)x-=g[i][j]*q[j];
        x/=g[i][i];
        assert(abs(x)<(1LL<<32));
        q[i]=llround(x);
        if(d[i])total+=q[i];
    }
    for(int i=0;i<n;i++)v[i]=d[i]?q[i]-total/h:0;
    X score=23*m*sq(S),linear=0,quad=0,loss=0;
    for(int i=0;i<n;i++){
        I u=0,w=0;
        for(int j=0;j<n;j++){
            u+=A[i][j]*q[j];
            w+=A[i][j]*v[j];
        }
        score+=X(q[i])*(u-2*S*m*r[i]);
        linear+=X(v[i])*(u-S*m*r[i]);
        quad+=X(v[i])*w;
        if(d[i]){
            I a[n];int count=0;
            for(int j=0;j<n;j++)if(i!=j && d[j])a[count++]=abs(m*(q[i]-q[j]));
            assert(count>=d[i]);
            partial_sort(a,a+d[i],a+count);
            for(int j=0;j<d[i];j++)loss+=sq(a[j]);
        }
    }
    loss=max({loss,nested(q,d,m,-1,0),pair_price(q,d,m,-1,0)});
    for(int k=1;k<=512;k*=2){
        if(m*(k*k*score+2*k*linear+quad)<2*(k+1)*(k+1)*loss)return 11;
    }
#ifdef PRICE_PLANE
    if(impossible_line(m*score-2*loss,m*linear-2*loss,m*quad-2*loss))return 12;
    if(plane(A,r,d,q,m,score,loss))return 13;
#endif
    return 0;
}
