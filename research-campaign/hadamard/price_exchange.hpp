// OpenAI Codex. Choose a trial by averaging degree-feasible completions.
// No correctness assumption is needed on the floating-point proposal.
static int exchange(I A[n][n],int* r,int* d,int m,I*q,X score){
    I z[n];
    double avg[n][n]={};
    copy(q,q+n,z);
    for(int round=0;round<=8;round++){
        frontier::Solver solver;
        if(score<0 || !solver.possible(z,d,score/(4*m)))return round ? 16:15;
        if(round==8)break;
        double work[n][n+1]={};
        for(int i=0;i<n;i++){
            int count=0;
            for(int j=0;j<n;j++){
                assert(solver.adj[i][j]==solver.adj[j][i]);
                if(solver.adj[i][j]){
                    assert(i!=j);
                    count++;
                    avg[i][j]+=4*m;
                }
                work[i][j]=A[i][j]-4*m*d[i]*(i==j)+avg[i][j]/(round+1);
            }
            assert(count==d[i]);
            work[i][n]=S*m*r[i];
        }
        for(int i=0;i<n;i++){
            assert(work[i][i]>0);
            for(int j=i+1;j<n;j++){
                double t=work[j][i]/work[i][i];
                for(int k=i+1;k<=n;k++)work[j][k]-=t*work[i][k];
            }
        }
        for(int i=n-1;i>=0;i--){
            double t=work[i][n];
            for(int j=i+1;j<n;j++)t-=work[i][j]*z[j];
            t/=work[i][i];
            assert(abs(t)<(1LL<<36));
            z[i]=llround(t);
        }
        score=23*m*sq(S);
        for(int i=0;i<n;i++){
            I u=0;
            for(int j=0;j<n;j++)u+=A[i][j]*z[j];
            score+=X(z[i])*(u-2*S*m*r[i]);
        }
    }
    return 0;
}
