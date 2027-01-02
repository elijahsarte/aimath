// Reserve costs for a pair at a specified vertex. Each non-source
// coordinate is a separate digit, bounded by its initial multiplicity.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using Row = std::array<int,16>;
struct Node { Row price,from,part; };
std::vector<Node> dp;
Row stock{},step{};
int root,source;
bool adj[16][16];

void emit(int s,int v){
    int u=dp[s].from[v];
    if(u<0) return;
    int t=dp[s].part[v];
    emit(t,u);
    emit(s-t,u);
    std::cout<<' '<<16*u+v;
}

int main(){
    std::cin.exceptions(std::ios::failbit|std::ios::badbit);
    std::cin>>root;
    if(root<0 || root>=16) return 1;
    for(int i=0;i<16;++i){
        int depth;
        std::cin>>depth;
        for(bool& b:adj[i]) std::cin>>b;
    }
    int cases;
    std::cin>>cases;
    while(cases-->0){
        for(int& x:stock){std::cin>>x;if(x<0||x>33)return 1;}
        source=int(std::max_element(stock.begin(),stock.end())-stock.begin());
        int available=stock[source];
        stock[source]=0;
        int size=1;
        std::vector<int> digits;
        for(int v=0;v<16;++v) if(stock[v]){
            step[v]=size;
            digits.push_back(v);
            if(size>1000000/(1+stock[v]))return 1;
            size*=1+stock[v];
        }
        dp.resize(size);
        int best=1000,cut=0;
        for(int s=0;s<size;++s){
            auto& row=dp[s];
            row.price.fill(1000);
            row.from.fill(-1);
            if(!s) row.price[source]=1;
            std::vector<int> subs{0};
            for(int v:digits){
                int n=(s/step[v])%(1+stock[v]);
                if(!n) continue;
                if(s==step[v]) row.price[v]=0;
                int len=int(subs.size());
                for(int j=1;j<=n;++j) for(int i=0;i<len;++i)
                    subs.push_back(subs[i]+j*step[v]);
            }
            Row low,part{};
            low.fill(1000);
            for(int t:subs){
                if(!t||t>s-t)continue;
                for(int v=0;v<16;++v){
                    int cost=dp[t].price[v]+dp[s-t].price[v];
                    if(cost<low[v]) low[v]=cost,part[v]=t;
                }
            }
            bool changed=true;
            while(changed){
                changed=false;
                for(int v=0;v<16;++v){
                    int cost=dp[0].price[v]+row.price[v];
                    if(cost<low[v]) low[v]=cost,part[v]=0;
                    for(int u=0;u<16;++u) if(adj[v][u]&&low[v]<row.price[u]){
                        row.price[u]=low[v];row.from[u]=v;row.part[u]=part[v];
                        changed=true;
                    }
                }
            }
        }
        for(int s=0;s<size;++s){
            int cost=dp[s].price[root]+dp[size-1-s].price[root];
            if(cost<best) best=cost,cut=s;
        }
        std::cout<<best;
        if(best<=available){emit(cut,root);emit(size-1-cut,root);}
        std::cout<<'\n';
    }
}
