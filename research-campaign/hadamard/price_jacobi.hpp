// OpenAI Codex. Monotone inactive scaling for profiles 9 and 14.
static void jacobi(int *B,int*d,int*weight){
    constexpr long long unit=1048576,den=24*263;
    long long t[n],margin[n];
    int ell[n]={},b[n]={},v[n]={},total=0,degrees=0;
    for(int j=0;j<n;j++){
        t[j]=unit;
        for(int k=0;k<n;k++)if(k!=j && B[n*j+k]==3){
            if(d[k])ell[j]++;else b[j]++;
        }
        int a=ell[j]+b[j]+d[j];
        assert(a<=4 && (!d[j] || (a==3 && ell[j]==0)));
        v[j]=abs(a-3);
        total+=v[j];
        degrees+=a;
    }
    assert(total<=13 && degrees==60);
    for(int pass=0;pass<=8;pass++){
        long long value=0;
        for(int j=0;j<n;j++)value+=v[j]*t[j];
        for(int j=0;j<n;j++)if(!d[j]){
            long long rhs=16*v[j]*value;
            for(int k=0;k<n;k++)if(!d[k] && k!=j && B[n*j+k]==3)rhs+=4*263*t[k];
            margin[j]=den*t[j]-rhs;
            assert(margin[j]>=0);
        }
        if(pass<8)for(int j=0;j<n;j++)if(!d[j] && !ell[j])
            t[j]=max(1LL,t[j]-margin[j]/den);
    }
    for(int i=0;i<n;i++){
        if(!d[i]){weight[i]=4096;continue;}
        long long D=unit*(24-4*d[i]);
        for(int j=0;j<n;j++)if(i!=j && B[n*i+j]==3){
            assert(!d[j] && ell[j] && t[j]==unit);
            assert(margin[j]>=(22-4*b[j])*263*unit);
            long long numerator=16*ell[j]*263*unit*unit;
            D-=(numerator+margin[j]-1)/margin[j];
        }
        assert(D>=12*unit);
        weight[i]=(49152*unit+D-1)/D;
        assert(weight[i]<=4096);
    }
}
