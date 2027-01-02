// OpenAI Codex. Subcubic graph realization in a restricted support.
#include <unordered_set>
namespace support {
struct Solver{
    unsigned graph[n]={};
    unordered_set<unsigned long long> failed;
    static unsigned long long encode(int*d){
        unsigned long long x=0;
        for(int i=n-1;i>=0;i--){
            assert(d[i]>=0 && d[i]<=3);
            x=(x<<2)|unsigned(d[i]);
        }
        return x;
    }
    bool search(int*d){
        unsigned long long key=encode(d);
        if(!key)return true;
        if(failed.count(key))return false;
        unsigned vertices=0;
        for(int i=0;i<n;i++)if(d[i])vertices|=1u<<i;
        int a=-1,best=1<<20;
        for(int i=0;i<n;i++)if(d[i]){
            int k=__builtin_popcount(graph[i]&vertices);
            if(k<d[i])return false;
            int count=d[i]==3?k*(k-1)*(k-2)/6:d[i]==2?k*(k-1)/2:k;
            if(count<best){a=i;best=count;}
        }
        assert(a>=0);
        int demand=d[a];
        d[a]=0;
        bool answer=choose(d,demand,graph[a]&vertices);
        d[a]=demand;
        if(!answer)failed.insert(key);
        return answer;
    }
    bool choose(int*d,int need,unsigned left){
        if(!need)return search(d);
        while(__builtin_popcount(left)>=need){
            int j=__builtin_ctz(left);
            left&=left-1;
            d[j]--;
            bool success=choose(d,need-1,left);
            d[j]++;
            if(success)return true;
        }
        return false;
    }
};
static bool possible(bool allow[n][n],int*d){
    Solver s;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        assert(allow[i][j]==allow[j][i] && (i!=j || !allow[i][j]));
        if(allow[i][j])s.graph[i]|=1u<<j;
    }
    return s.search(d);
}
}
