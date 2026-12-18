// OpenAI Codex. Upper price via an arbitrary correction on active sites.
namespace resolvent {
static bool excludes(int*B,int*r,int*d,int m,bool allow[n][n]){
    I A[n][n],q[n],err[n];
    double w[n][n+1];
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++){
            assert(!d[i] || !d[j] || i==j || B[i*n+j]==-1);
            A[i][j]=m*(B[i*n+j]+4*d[i]*(i==j));
            w[i][j]=A[i][j];
        }
        w[i][n]=m*S*r[i];
    }
    for(int i=0;i<n;i++){
        assert(w[i][i]>0);
        for(int j=i+1;j<n;j++){
            double a=w[j][i]/w[i][i];
            for(int t=i+1;t<=n;t++)w[j][t]-=a*w[i][t];
        }
    }
    for(int i=n-1;i>=0;i--){
        double x=w[i][n];
        for(int j=i+1;j<n;j++)x-=w[i][j]*q[j];
        x/=w[i][i];
        assert(abs(x)<(1LL<<32));
        q[i]=llround(x);
    }
    X score=23*m*sq(S);
    for(int i=0;i<n;i++){
        I u=0;
        for(int j=0;j<n;j++)u+=A[i][j]*q[j];
        score+=X(q[i])*(u-2*m*S*r[i]);
        err[i]=u-m*S*r[i];
        assert(abs(err[i])<(1LL<<36));
    }
    X budget=2016*m*score;
    for(int a:{4,5,6,7,8}){
        star::Search test;
        for(int i=0;i<n;i++){
            if(!d[i]){test.options[i].push_back({0,0});continue;}
            auto add=[&](unsigned mask){
                X loss=0;
                I sum=0;
                for(unsigned t=mask;t;t&=t-1){
                    I diff=m*(q[i]-q[__builtin_ctz(t)]);
                    loss+=sq(diff);sum+=diff;
                }
                assert(2016%(24+4*d[i])==0);
                X cost=(2016*a-252*a*a)*loss+(2016/(24+4*d[i]))*sq(a*sum-err[i]);
                if(cost<=budget)test.options[i].push_back({mask,cost});
            };
            for(int j=0;j<n;j++)if(d[j] && allow[i][j]){
                unsigned u=1u<<j;
                if(d[i]==1){add(u);continue;}
                for(int k=0;k<j;k++)if(d[k] && allow[i][k]){
                    unsigned v=u|(1u<<k);
                    if(d[i]==2){add(v);continue;}
                    assert(d[i]==3);
                    for(int t=0;t<k;t++)if(d[t] && allow[i][t])add(v|(1u<<t));
                }
            }
            if(test.options[i].empty())return true;
        }
        if(test.impossible(budget) || diffuse::improves(test,budget) ||
                block::excludes(test,budget))return true;
    }
    return false;
}
}
