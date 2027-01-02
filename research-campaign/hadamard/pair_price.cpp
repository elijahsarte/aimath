// OpenAI Codex. Simple-edge dual refinement.
#include "price30.cpp"
#include "sorted30.hpp"
#include "pair_price.hpp"
extern "C" int deep(int* B, int* r, int* d) {
    int m=0;
    for(int i=0;i<n;i++){
        assert(0<=d[i] && d[i]<=3 && abs(r[i])<=7);
        m+=d[i];
    }
    assert(!(m%2) && m>0 && m<=60);
    m/=2;
    for(int side:{1,-1}){
        I A[n][n];
        double g[n][n+1];
        for(int i=0;i<n;i++){
            for(int j=0;j<n;j++){
                assert(abs(B[i*n+j])<=24);
                A[i][j]=m*(B[i*n+j]-4*side*d[i]*(i==j))+(side==1?4*d[i]*d[j]:0);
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
        I q[n];
        for(int i=n-1;i>=0;i--){
            double v=g[i][n];
            for(int j=i+1;j<n;j++)v-=g[i][j]*q[j];
            v/=g[i][i];
            assert(abs(v)<(1LL<<32));
            q[i]=llround(v);
        }
        X score=23*m*sq(S),error=0;
        I dot=0;
        for(int i=0;i<n;i++){
            I u=0;
            for(int j=0;j<n;j++)u+=A[i][j]*q[j];
            score+=X(q[i])*(u-2*S*m*r[i]);
            error+=sq(u-S*m*r[i]);
            dot+=q[i]*d[i];
        }
        if(side==-1 && score<0)return 1;
        if(side==1 && 4*m*score>9*error)return 2;
        X loss=0;
        for(int i=0;i<n;i++)if(d[i]){
            I a[n];int h=0;
            for(int j=0;j<n;j++)if(i!=j && d[j]){
                a[h++]=abs(side==1 ? m*(q[i]+q[j])-dot : m*(q[i]-q[j]));
            }
            if(h<d[i])return 3;
            partial_sort(a,a+d[i],a+h);
            for(int j=0;j<d[i];j++)loss+=sq(a[j]);
        }
        if(side==-1 && m*score<2*loss)return 4;
        if(side==-1 && m*score<2*nested(q,d,m,side,dot))return 7;
        if(side==-1 && m*score<2*pair_price(q,d,m,side,dot))return 9;
        if(side==1){
            I a[60];int h=0;
            for(int i=0;i<n;i++)for(int j=0;j<d[i];j++)a[h++]=q[i];
            sort(a,a+h);
            X rearr=0;
            for(int j=0;j<h;j++)rearr+=sq(m*(a[j]+a[h-1-j])-dot);
            if(4*m*score+2*max(loss,rearr)>9*error)return 5;
            if(256*m*score+170*max(loss,rearr)>32832*error)return 6;
            if(256*m*score+170*nested(q,d,m,side,dot)>32832*error)return 8;
            if(256*m*score+170*pair_price(q,d,m,side,dot)>32832*error)return 10;
        }
    }
    return 0;
}
