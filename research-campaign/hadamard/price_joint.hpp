// OpenAI Codex. Test one family of common neighbor sets against both bounds.
namespace joint {
struct Item{unsigned mask; X upper,lower;};
static bool excludes(I A[n][n],int*r,int*d,int m,I*z,X top,I*q,I dot,X bottom){
    I e[n];
    for(int i=0;i<n;i++){
        I row=0;
        e[i]=-m*S*r[i];
        for(int j=0;j<n;j++){
            row+=A[i][j]+m;
            e[i]+=A[i][j]*z[j];
            assert(A[i][j]>=-m);
        }
        assert(row<=40*m && abs(z[i])<(1LL<<32));
        assert(abs(e[i])<(1LL<<36));
    }
    for(auto [a,b]:{pair<int,int>{1,3},{1,2}}){
        vector<Item> items[n];
        X ub=40*m*top, lb=3069*b*b*bottom;
        assert(ub>=0 && lb>=0 && ub<(X(1)<<99) && lb<(X(1)<<110));
        for(int i=0;i<n;i++){
            auto add=[&](unsigned mask){
                X up=0,low=0;
                I err=e[i],sum=0;
                for(unsigned t=mask;t;t&=t-1){
                    int j=__builtin_ctz(t);
                    I u=m*(z[i]-z[j]),v=m*(q[i]+q[j])-dot;
                    up+=80*sq(u);err-=4*u;
                    low+=sq(v);sum+=v;
                }
                up+=sq(err);
                low=3069*(4*a*b-2*a*a)*low-4096*a*a*sq(sum);
                assert(low>=0);
                if(up<=ub && low<=lb)items[i].push_back({mask,up,low});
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
            if(items[i].empty())return true;
        }
        for(int k:{0,1,4,16,64,256,1024,-1}){
            int x=k<0?1:k,y=k<0?0:16;
            star::Search test;
            for(int i=0;i<n;i++)for(auto o:items[i])
                test.options[i].push_back({o.mask,(3069*b*b*x)*o.upper+(40*y)*o.lower});
            if(test.impossible((3069*b*b*x)*ub+(40*y)*lb))return true;
            for(int i=0;i<n;i++){
                unsigned j=0;
                for(auto o:items[i])if(j<test.options[i].size() && test.options[i][j].mask==o.mask)
                    items[i][j++]=o;
                assert(j==test.options[i].size());
                items[i].resize(j);
            }
        }
    }
    return false;
}
}
