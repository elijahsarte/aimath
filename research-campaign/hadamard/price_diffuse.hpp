// OpenAI Codex. Pairwise reparametrization of reciprocal incidence costs.
namespace diffuse {
static bool improves(star::Search& test,X budget){
    X base=0;
    for(int i=0;i<n;i++)base+=test.minimum[i];
    if(budget>4*base)return false;
    constexpr X inf=X(1)<<118,cap=X(1)<<96;
    for(int sweep=0;sweep<4;sweep++){
        bool moved=false;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            if(test.options[i].size()<2 || test.options[j].size()<2)continue;
            X a[]={inf,inf},b[]={inf,inf};
            for(auto o:test.options[i]){
                int k=(o.mask>>j)&1;
                a[k]=min(a[k],o.cost);
            }
            if(a[0]==inf || a[1]==inf)continue;
            for(auto o:test.options[j]){
                int k=(o.mask>>i)&1;
                b[k]=min(b[k],o.cost);
            }
            if(b[0]==inf || b[1]==inf)continue;
            X delta=((b[1]-b[0])-(a[1]-a[0]))/2;
            delta=max(-cap,min(cap,delta));
            if(!delta)continue;
            for(auto &o:test.options[i])if((o.mask>>j)&1)o.cost+=delta;
            for(auto &o:test.options[j])if((o.mask>>i)&1)o.cost-=delta;
            moved=true;
        }
        if(!moved)return false;
        if(test.impossible(budget))return true;
    }
    return false;
}
}
