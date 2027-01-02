// OpenAI Codex. Exact squared-distance threshold by sorted five-stub search.
#include <unordered_map>

namespace frontier{
struct Solver{
    int h=0,degree[n]={};
    X cost[n][n]={};
    int index[n];
    bool adj[n][n]={};
    unordered_map<unsigned,X> failed;
    bool visit(int j,unsigned state,X budget){
        if(budget<0)return false;
        if(j==h)return !state;
        unsigned key=(state<<5)|unsigned(j);
        auto previous=failed.find(key);
        if(previous!=failed.end() && previous->second>=budget)return false;
        int idx[5],count[5]={},k=0,total=0;
        X need=0;
        for(unsigned y=state;y;y>>=5){
            int i=int(y&31)-1;
            assert(i>=0 && i<j && total<5);
            if(!k || idx[k-1]!=i)idx[k++]=i;
            int t=count[k-1]++;
            if(j+t>=h)return false;
            need+=cost[i][j+t];
            total++;
        }
        if(need>budget)return false;
        for(unsigned mask=(1U<<k);mask-->0;){
            int fresh=degree[j]-__builtin_popcount(mask);
            if(fresh<0 || fresh>h-j-1 || total+2*fresh-degree[j]>5)continue;
            unsigned next=0;
            X spent=0;
            for(int a=0;a<k;a++){
                int used=(mask>>a)&1;
                if(used)spent+=cost[idx[a]][j];
                for(int u=used;u<count[a];u++)next=(next<<5)|unsigned(idx[a]+1);
            }
            for(int u=0;u<fresh;u++)next=(next<<5)|unsigned(j+1);
            if(visit(j+1,next,budget-spent)){
                for(int a=0;a<k;a++)if((mask>>a)&1){
                    int u=index[idx[a]],v=index[j];
                    adj[u][v]=adj[v][u]=true;
                }
                return true;
            }
        }
        // Reversing the left tuple in a transition can create duplicate
        // encodings, but equal labels are contiguous and no states merge falsely.
        failed[key]=budget;
        return false;
    }
    bool possible(I* q,int* d,X budget){
        for(int i=0;i<n;i++)if(d[i])index[h++]=i;
        sort(index,index+h,[q](int i,int j){return q[i]<q[j];});
        for(int i=0;i<h;i++){
            degree[i]=d[index[i]];
            for(int j=0;j<i;j++)cost[j][i]=sq(q[index[i]]-q[index[j]]);
        }
        if(!visit(0,0,budget))return false;
        X actual=0;
        for(int i=0;i<n;i++){
            int count=0;
            assert(!adj[i][i]);
            for(int j=0;j<n;j++)if(adj[i][j]){
                assert(adj[j][i]);
                count++;
                if(i<j)actual+=sq(q[i]-q[j]);
            }
            assert(count==d[i]);
        }
        assert(actual<=budget);
        return true;
    }
};
}

static bool cut_excludes(I* q,int* d,int m,X score){
    return score<0 || !frontier::Solver().possible(q,d,score/(4*m));
}
