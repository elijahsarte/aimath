// OpenAI Codex. Diagonal lower bounds from the known incident stars.
static void correction(int* B,int*d,int* weight){
    constexpr int scale=3465; // common multiple of 5, 7, 9, 11
    int active[n]={},fixed[n]={},variance=0;
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++)if(i!=j){
            assert(B[i*n+j]==B[j*n+i] && (B[i*n+j]==-1 || B[i*n+j]==3));
            if(B[i*n+j]==3){
                assert(!d[i] || !d[j]);
                if(d[j])active[i]++;
                else fixed[i]++;
            }
        }
        int a=d[i]+active[i]+fixed[i];
        assert(a<=4 && (!d[i] || a==3));
        variance+=(a-3)*(a-3);
    }
    assert(8*variance<=263);
    for(int i=0;i<n;i++){
        if(!d[i]){weight[i]=4096;continue;}
        int D=scale*(24-4*d[i]);
        for(int j=0;j<n;j++)if(i!=j && B[i*n+j]==3){
            int den=11-2*fixed[j];
            assert(den>=5 && active[j]>=1);
            D-=(8*active[j]*scale+den-1)/den;
        }
        assert(D>=12*scale);
        weight[i]=(49152*scale+D-1)/D;
        assert(weight[i]<=4096);
    }
}
