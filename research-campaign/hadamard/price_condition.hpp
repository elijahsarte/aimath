// OpenAI Codex. Recondition the Gram matrices on a possible edge.
namespace condition {
static bool excludes(int* source,int*r,int*degrees){
    int B[n*n],d[n],m=0;
    copy(source,source+n*n,B);
    copy(degrees,degrees+n,d);
    for(int i=0;i<n;i++)m+=d[i];
    assert(m%2==0);
    m/=2;
    while(m>=2){
        int rep[n],remaining[n]={};
        int memo[n][n]={};
        bool allow[n][n]={};
        for(int i=0;i<n;i++){
            rep[i]=i;
            for(int j=0;j<i;j++)if(d[i]==d[j] && r[i]==r[j]){
                bool twin=true;
                for(int k=0;k<n;k++)if(k!=i && k!=j)
                    twin&=B[n*i+k]==B[n*j+k];
                if(twin){rep[i]=rep[j];break;}
            }
        }
        for(int i=0;i<n;i++)if(d[i])for(int j=0;j<i;j++)if(d[j] && B[i*n+j]==-1){
            int& result=memo[min(rep[i],rep[j])][max(rep[i],rep[j])];
            if(!result){
                B[i*n+j]=B[j*n+i]=3;
                d[i]--;d[j]--;
                result=deep(B,r,d)?-1:1;
                d[i]++;d[j]++;
                B[i*n+j]=B[j*n+i]=-1;
            }
            if(result==1){
                allow[i][j]=allow[j][i]=true;
                remaining[i]++;remaining[j]++;
            }
        }
        int force=-1;
        for(int i=0;i<n;i++)if(d[i]){
            if(remaining[i]<d[i])return true;
            if(remaining[i]==d[i])force=i;
        }
        if(force<0)return false;
        for(int j=0;j<n;j++)if(allow[force][j]){
            B[n*force+j]=B[n*j+force]=3;
            d[force]--;d[j]--;m--;
        }
        assert(!d[force] && m>=0);
        if(m && deep(B,r,d))return true;
    }
    return false;
}
}
