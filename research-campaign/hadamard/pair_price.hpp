// OpenAI Codex. Dual for simple edges with prescribed degrees.
X pair_price(I *q,int *d,int m,int side,I dot){
    int index[n],h=0;
    for (int i=0;i<n;i++) if(d[i]) index[h++]=i;
    X costs[n][n];
    for(int i=0;i<h;i++)for(int j=0;j<i;j++)
        costs[i][j]=costs[j][i]=sq(side==1?m*(q[index[i]]+q[index[j]])-dot:m*(q[index[i]]-q[index[j]]));
    X y[n]={0},best=0;
    for(int step=0;step<8;step++){
        X price=0;
        for(int k=0;k<h;k++){
            int i=(step%2?h-1-k:k);
            X first=X(1)<<89,second=first,third=first;
            for(int j=0;j<h;j++)if(i!=j){
                X a=costs[i][j]-y[j];
                if(a<first){third=second;second=first;first=a;}
                else if(a<second){third=second;second=a;}
                else if(a<third)third=a;
            }
            X target=d[index[i]]==1?first:(d[index[i]]==2?second:third);
            y[i]=(target+y[i])/2;
            assert(y[i]<X(1)<<88 && y[i]>-(X(1)<<88));
            price+=d[index[i]]*y[i];
        }
        for(int i=0;i<h;i++)for(int j=0;j<i;j++)
            price-=max(X(0),y[i]+y[j]-costs[i][j]);
        best=max(best,price);
    }
    return 2*best;
}
