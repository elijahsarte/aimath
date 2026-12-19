// OpenAI Codex. Couple the conditional fields at each active site.
namespace gradient {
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
        I v=field(i,o.mask),D=24+4*d[i];
        I t=0,lo=0,hi=0;
        X best=0;
        for(int step=0;step<6;step++){
            X value=-8*D*sq(t);
            I sum=0;
            for(unsigned u=o.mask;u;u&=u-1){
                int j=__builtin_ctz(u);
                auto &choices=sorted[j][i];
                assert(!choices.empty());
                I goal=v+2016*(4-a)*m*(q[i]-q[j])+8*t;
                auto p=lower_bound(choices.begin(),choices.end(),goal);
                if(p!=choices.begin() && (p==choices.end() ||
                           goal-*prev(p)<=*p-goal))--p;
                I delta=goal-*p-8*t;
                assert(abs(delta)<(1LL<<56));
                sum+=delta;
                value+=sq(delta)+X(16)*t*delta;
            }
            best=max(best,value);
            I next=sum/D;
            if(next==t)break;
            if(!step){lo=min(t,next);hi=max(t,next);t=next;}
            else{
                if(next<t)hi=t;
                else lo=t;
                if(hi-lo<2)break;
                t=(lo+hi)/2;
            }
        }
        o.cost+=best/(8*2016);
    }
    return test.impossible(budget) || diffuse::improves(test,budget) || block::excludes(test,budget);
}
}
