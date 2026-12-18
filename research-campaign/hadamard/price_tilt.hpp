// OpenAI Codex. Trial coordinates from the oriented nearest-neighbor loss.
static bool tilt(I A[n][n],int* r,int* d,I* q,int m){
    I v[n]={};
    for(int i=0;i<n;i++)if(d[i]){
        pair<I,int> costs[n];
        int count=0;
        for(int j=0;j<n;j++)if(i!=j && d[j])
            costs[count++]={abs(q[i]-q[j]),j};
        assert(count>=d[i]);
        partial_sort(costs,costs+d[i],costs+count);
        for(int k=0;k<d[i];k++){
            int j=costs[k].second;
            v[i]+=q[i]-q[j];
            v[j]+=q[j]-q[i];
        }
    }
    for(int t:{16,8,32,64}){
        I z[n];
        for(int i=0;i<n;i++){
            z[i]=q[i]+v[i]/t;
            assert(abs(z[i])<(1LL<<36));
        }
        X score=23*m*sq(S),loss=0;
        for(int i=0;i<n;i++){
            I u=0;
            for(int j=0;j<n;j++)u+=A[i][j]*z[j];
            score+=X(z[i])*(u-2*S*m*r[i]);
            if(d[i]){
                I costs[n];
                int count=0;
                for(int j=0;j<n;j++)if(i!=j && d[j])
                    costs[count++]=abs(m*(z[i]-z[j]));
                partial_sort(costs,costs+d[i],costs+count);
                for(int j=0;j<d[i];j++)loss+=sq(costs[j]);
            }
        }
        loss=max({loss,nested(z,d,m,-1,0),pair_price(z,d,m,-1,0)});
        if(m*score<2*loss)return true;
    }
    return false;
}
