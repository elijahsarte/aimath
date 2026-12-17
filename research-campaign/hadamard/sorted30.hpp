// OpenAI Codex. Exact lower cost from every nested pair of cuts.
X nested(I *q,int *d,int m,int side,I dot){
    int index[n];int h=0;
    for(int i=0;i<n;i++)if(d[i])index[h++]=i;
    sort(index,index+h,[q](int i,int j){return q[i]<q[j];});
    I base=q[index[0]];
    X result=0;
    for(int i=0;i<h;i++){
        I x=q[index[i]];
        if(side==1)
            result+=X(d[index[i]])*(2*sq(m*(x+base)-dot)-sq(2*m*base-dot));
        else result+=2*X(d[index[i]])*sq(m*(x-base));
    }
    int demand[n+1]={0};
    for(int i=h-1;i>=0;i--)demand[i]=demand[i+1]+d[index[i]];
    for(int i=1;i<h;i++){
        I a=q[index[i]]-q[index[i-1]];
        if(!a)continue;
        for(int j=i;j<h;j++){
            I b=q[index[j]]-q[index[j-1]];
            if(!b)continue;
            // L prefix [0,i), R suffix [j,h), M middle [i,j).
            // N is number of undirected L-R edges.
            int l=2*m-demand[i],r=demand[j],gap=h-j;
            int lo=0,hi=min(l,r);
            int lm=0,rm=0,lr=0,rl=0;
            for(int k=0;k<i;k++){
                int z=d[index[k]];
                lm+=max(0,z-(j-1));
                lr+=min(z,gap);
            }
            for(int k=j;k<h;k++){
                int z=d[index[k]];
                rm+=max(0,z-(h-i-1));
                rl+=min(z,i);
            }
            lo=max(lm,rm);hi=min({hi,lr,rl});
            int mid=demand[i]-demand[j];
            lo=max({lo,l-i*(i-1)-mid,r-gap*(gap-1)-mid});
            if(i==j){
                lo+=((lo^l)&1);
                hi-=((hi^l)&1);
            }
            // Sum A_{uv} for u>=i,v>=j is r-N.
            int t=side==1?r-hi:r-lo;
            result+=X(2*side)*m*m*a*b*t*(i==j?1:2);
        }
    }
    return result;
}
