// OpenAI Codex. Price on the whole affine contrast line over the reals.
// Compare nonnegative fractions without forming a product of 128-bit inputs.
static bool greater_fraction(X a,X b,X c,X d){
    assert(a>=0 && c>=0 && b>0 && d>0);
    while(true){
        if(a/b!=c/d)return a/b>c/d;
        a%=b;c%=d;
        if(a==0 || c==0)return a>0;
        X p=a,q=b;
        a=d;b=c;c=q;d=p;
    }
}

static bool impossible_line(X F,X P,X Q){
    if(F<0 || Q<0)return true;
    if(P<0)P=-P;
    if(P==0)return false;
    return F==0 || greater_fraction(P,F,Q,P);
}

static bool plane(I A[n][n],int* r,int* d,I* q,int m,X score,X loss){
    // Project q onto vectors constant on the support of d in the A inner product.
    int group[n],t=1;
    double g[n][n+1]={};
    for(int i=0;i<n;i++)group[i]=d[i]?0:t++;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        g[group[i]][group[j]]+=A[i][j];
        g[group[i]][t]+=double(A[i][j])*q[j];
    }
    for(int i=0;i<t;i++){
        assert(g[i][i]>0);
        for(int j=i+1;j<t;j++){
            double a=g[j][i]/g[i][i];
            for(int k=i+1;k<=t;k++)g[j][k]-=a*g[i][k];
        }
    }
    I p[n]={},v[n];
    for(int i=t-1;i>=0;i--){
        double y=g[i][t];
        for(int j=i+1;j<t;j++)y-=g[i][j]*p[j];
        y/=g[i][i];
        assert(abs(y)<(1LL<<35));
        p[i]=llround(y);
    }
    for(int i=0;i<n;i++)v[i]=q[i]-p[group[i]];
    X linear=0,quad=0;
    for(int i=0;i<n;i++){
        I u=0,w=0;
        for(int j=0;j<n;j++){
            u+=A[i][j]*q[j];
            w+=A[i][j]*v[j];
        }
        linear+=X(v[i])*(u-S*m*r[i]);
        quad+=X(v[i])*w;
    }
    return impossible_line(m*score-2*loss,m*linear-2*loss,m*quad-2*loss);
}
