// OpenAI Codex. Lower dual retaining the centered square.
namespace signless {
static bool reject(star::Search &test,int*d,int m,I*q,I dot,int a,int b,int*w,X budget){
    vector<I> sorted[n][n];
    auto field=[&](int i,unsigned mask){
        I sum=0;
        for(unsigned u=mask;u;u&=u-1)sum+=m*(q[i]+q[__builtin_ctz(u)])-dot;
        assert(abs(sum)<(1LL<<41) && 0<w[i] && w[i]<=4096);
        return a*w[i]*sum;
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
            I goal=12276*(b-a)*(m*(q[i]+q[j])-dot)-v;
            auto p=lower_bound(choices.begin(),choices.end(),goal);
            I delta=1LL<<58;
            if(p!=choices.end())delta=min(delta,abs(goal-*p));
            if(p!=choices.begin())delta=min(delta,abs(goal-*prev(p)));
            assert(delta<(1LL<<58));
            o.cost+=sq(delta)/73728;
        }
    }
    return test.impossible(budget) || diffuse::improves(test,budget) || block::excludes(test,budget);
}
}
