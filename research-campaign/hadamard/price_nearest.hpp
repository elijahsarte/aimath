// OpenAI Codex. Closest conditional gradients on adjacent stars.
namespace nearest {
static bool reject(star::Search &test,int*d,int m,I*q,I*err,int a,X budget){
    vector<I> sorted[n][n];
    auto field=[&](int i,unsigned mask){
        assert(d[i]>0 && 2016%(24+4*d[i])==0);
        I sum=-err[i];
        for(unsigned u=mask;u;u&=u-1)sum+=a*m*(q[i]-q[__builtin_ctz(u)]);
        assert(abs(sum)<(1LL<<43));
        return 4*(2016/(24+4*d[i]))*sum;
    };
    for(int i=0;i<n;i++)if(d[i]){
        for(auto o:test.options[i]){
            I v=field(i,o.mask);
            for(unsigned u=o.mask;u;u&=u-1)sorted[i][__builtin_ctz(u)].push_back(v);
        }
        for(int j=0;j<n;j++)sort(sorted[i][j].begin(),sorted[i][j].end());
    }
    for(int i=0;i<n;i++)if(d[i])for(auto &o:test.options[i]){
        I v=field(i,o.mask);
        for(unsigned u=o.mask;u;u&=u-1){
            int j=__builtin_ctz(u);
            auto &choices=sorted[j][i];
            assert(!choices.empty());
            I goal=v+2016*(4-a)*m*(q[i]-q[j]);
            auto p=lower_bound(choices.begin(),choices.end(),goal);
            I delta=1LL<<56;
            if(p!=choices.end())delta=min(delta,abs(goal-*p));
            if(p!=choices.begin())delta=min(delta,abs(goal-*prev(p)));
            assert(delta<(1LL<<56));
            o.cost+=sq(delta)/(8*2016);
        }
    }
    return test.impossible(budget) || diffuse::improves(test,budget) || block::excludes(test,budget);
}
}
