// OpenAI Codex. Nonuniform centered quadratic tangents.
namespace vector_price {
static bool excludes(int*d,int m,I*q,I dot,int*weight,X allowance){
    I trial[n];
    for(int i=0;i<n;i++)trial[i]=q[i]/2;
    X budget=3069*allowance;
    for(int round=0;round<5;round++){
        I center=0;
        for(int i=0;i<n;i++)center+=trial[i]*d[i];
        star::Search test;
        auto tangent=[&](int i,int j){return m*(trial[i]+trial[j])-center;};
        for(int i=0;i<n;i++){
            auto add=[&](unsigned mask){
                X price=0;
                I sum=0;
                for(unsigned t=mask;t;t&=t-1){
                    int j=__builtin_ctz(t);
                    I v=tangent(i,j),u=m*(q[i]+q[j])-dot;
                    sum+=v;
                    price+=X(v)*(4*u-2*v);
                }
                test.options[i].push_back({mask,3069*price-weight[i]*sq(sum)});
            };
            if(!d[i])add(0);
            for(int j=0;d[i] && j<n;j++)if(d[j] && j!=i){
                unsigned u=1u<<j;
                if(d[i]==1){add(u);continue;}
                for(int k=0;k<j;k++)if(d[k] && k!=i){
                    unsigned v=u|(1u<<k);
                    if(d[i]==2){add(v);continue;}
                    assert(d[i]==3);
                    for(int h=0;h<k;h++)if(d[h] && h!=i)add(v|(1u<<h));
                }
            }
        }
        if(test.impossible(budget) || diffuse::improves(test,budget))return true;
        I next[n];
        for(int i=0;i<n;i++){
            I sum=0;
            unsigned mask=min_element(test.options[i].begin(),test.options[i].end(),
               [](auto a,auto b){return a.cost<b.cost;})->mask;
            for(unsigned t=mask;t;t&=t-1)sum+=tangent(i,__builtin_ctz(t));
            I target=q[i]-sum*weight[i]/(12276*m);
            next[i]=max(-(1LL<<32),min(1LL<<32,(2*trial[i]+target)/3));
        }
        copy(next,next+n,trial);
    }
    return false;
}
}
