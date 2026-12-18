// OpenAI Codex. Check all forced endpoint prices from a given star.
// Then shift all incoming marginal differences to that center.
namespace block {
static bool excludes(star::Search& test,X budget){
    X base=0;
    for(int i=0;i<n;i++)base+=test.minimum[i];
    if(budget>4*base)return false;
    constexpr X inf=X(1)<<118,cap=X(1)<<96;
    for(int round=0;round<5;round++){
        for(int k=0;k<n;k++){
            int i=round%2?n-1-k:k;
            if(test.options[i].size()<2)continue;
            X best[n][2],shift[n]={};
            for(int j=0;j<n;j++)if(i!=j){
                best[j][0]=best[j][1]=inf;
                for(auto o:test.options[j]){
                    int bit=(o.mask>>i)&1;
                    best[j][bit]=min(best[j][bit],o.cost);
                }
                if(best[j][0]==inf || best[j][1]==inf)continue;
                shift[j]=max(-cap,min(cap,(best[j][1]-best[j][0])/(round==4?1:2)));
            }
            int kept=0;
            for(auto o:test.options[i]){
                X price=o.cost;
                bool possible=true;
                for(int j=0;j<n;j++)if(i!=j){
                    X val=best[j][(o.mask>>j)&1];
                    if(val==inf){possible=false;break;}
                    price+=val;
                }
                if(!possible || price>budget)continue;
                for(unsigned t=o.mask;t;t&=t-1)o.cost+=shift[__builtin_ctz(t)];
                test.options[i][kept++]=o;
            }
            if(!kept)return true;
            test.options[i].resize(kept);
            for(int j=0;j<n;j++)if(shift[j])
                for(auto &o:test.options[j])if((o.mask>>i)&1)o.cost-=shift[j];
        }
        if(test.impossible(budget))return true;
    }
    return false;
}
}
