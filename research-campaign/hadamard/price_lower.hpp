// OpenAI Codex. Centered pair dual with a local star correction.
namespace lower_star {
static bool excludes(int* B,int*r,int*d,int m){
    I A[n][n],q[n];
    double g[n][n+1];
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++){
            A[i][j]=m*(B[i*n+j]-4*d[i]*(i==j))+4*d[i]*d[j];
            g[i][j]=A[i][j];
        }
        g[i][n]=S*m*r[i];
    }
    for(int i=0;i<n;i++){
        assert(g[i][i]>0);
        for(int j=i+1;j<n;j++){
            double a=g[j][i]/g[i][i];
            for(int k=i+1;k<=n;k++)g[j][k]-=a*g[i][k];
        }
    }
    I dot=0;
    for(int i=n-1;i>=0;i--){
        double x=g[i][n];
        for(int j=i+1;j<n;j++)x-=g[i][j]*q[j];
        x/=g[i][i];
        assert(abs(x)<(1LL<<32));
        q[i]=llround(x);
        dot+=q[i]*d[i];
    }
    X score=23*m*sq(S),error=0;
    for(int i=0;i<n;i++){
        I u=0;
        for(int j=0;j<n;j++)u+=A[i][j]*q[j];
        score+=X(q[i])*(u-2*S*m*r[i]);
        error+=sq(u-S*m*r[i]);
    }
    // p = numerator / denominator
    for(auto [a,b]:{pair<int,int>{1,3},{2,5},{1,2},{3,5}}){
        X budget=(256*error-m*score)*(3069*b*b);
        star::Search test;
        for(int i=0;i<n;i++){
            auto add=[&](unsigned mask){
                X loss=0;
                I sum=0;
                for(unsigned t=mask;t;t&=t-1){
                    I v=m*(q[i]+q[__builtin_ctz(t)])-dot;
                    sum+=v;loss+=sq(v);
                }
                X value=3069*(4*a*b-2*a*a)*loss-4096*a*a*sq(sum);
                assert(value>=0);
                if(value<=budget)test.options[i].push_back({mask,value});
            };
            if(!d[i])add(0);
            for(int j=0;d[i] && j<n;j++)if(d[j] && j!=i){
                unsigned u=1u<<j;
                if(d[i]==1){add(u);continue;}
                for(int k=0;k<j;k++)if(d[k] && k!=i){
                    unsigned v=u|(1u<<k);
                    if(d[i]==2){add(v);continue;}
                    assert(d[i]==3);
                    for(int h=0;h<k;h++)if(d[h] && h!=i)add(v|(1u<<h));
                }
            }
            if(test.options[i].empty())return true;
        }
        if(test.impossible(budget))return true;
    }
    return false;
}
}
