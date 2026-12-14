// Enumerate all minimal odd profiles of the prism at ceiling sum 17.
// Every pruning decision is a sequence of legal moves on a lower bound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
using State = std::array<int,16>;
int root,depth[16],order[16],parent[16];
bool adj[16][16];
long long nodes,frontier,remain;
State stock{};

bool easy(State a){
    for(int i=15;i>0;--i){
        int v=order[i];
        a[parent[v]]+=a[v]/2;
    }
    return a[root]>=2;
}

using Key=__uint128_t;
struct Hash {
    std::size_t operator()(Key x) const {
        return std::uint64_t(x) ^ (std::uint64_t(x>>64)*0x9e3779b97f4a7c15ULL);
    }
};
std::unordered_set<Key,Hash> missed;
int alt[32][16];
bool alternate(State a, int k){
    for(int i=15;i>0;--i){
        int v=order[i];
        a[alt[k][v]]+=a[v]/2;
    }
    return a[root]>=2;
}
// Search away from the target first in the recursion order only when
// no closer move has succeeded. A timeout leaves an explicit residual.
bool try_moves(State& a, int& fuel){
    if(--fuel<0) return false;
    if(easy(a)) return true;
    Key key=0;
    for(int x:a) key=64*key+x;
    if(missed.count(key)) return false;
    for(int k=0;k<32;++k) if(alternate(a,k)) return true;
    for(int d=-1;d<=1;++d)
        for(int i=1;i<16;++i){
            int v=order[i];
            if(a[v]<2) continue;
            for(int j=0;j<16;++j){
                int u=order[j];
                if(depth[u]-depth[v]!=d || !adj[v][u]) continue;
                a[v]-=2; ++a[u];
                bool success=try_moves(a,fuel);
                a[v]+=2; --a[u];
                if(success || fuel<0) return success;
            }
        }
    if(missed.size()<1500000) missed.insert(key);
    return false;
}

void visit(int i,int left){
    ++nodes;
    if(left==0){
        ++frontier;
        int fuel=20000;
        if(!try_moves(stock,fuel)){
            ++remain;
            for(int x:stock) std::cout<<x<<' ';
            std::cout<<'\n';
        }
        return;
    }
    int v=order[i];
    for(int j=(i==15?left:0);j<=left;++j){
        stock[v]=j?2*j-1:0;
        if(j && easy(stock)) break;
        visit(i+1,left-j);
    }
    stock[v]=0;
}

int main(){
    std::cin.exceptions(std::ios::failbit|std::ios::badbit);
    std::cin>>root;
    if(root<0 || root>=16) return 1;
    for(int i=0;i<16;++i){
        order[i]=i;
        std::cin>>depth[i];
        for(bool& b:adj[i]) std::cin>>b;
    }
    std::sort(order,order+16,[](int u,int v){
        return depth[u]!=depth[v]?depth[u]<depth[v]:u<v;
    });
    if(order[0]!=root || depth[root]!=0) return 1;
    for(int i=1;i<16;++i){
        int v=order[i];parent[v]=-1;
        for(int u:order)
            if(adj[v][u] && depth[u]+1==depth[v]){parent[v]=u;break;}
        if(parent[v]<0) return 1;
    }
    unsigned seed=314159;
    for(auto& choice:alt)
        for(int i=1;i<16;++i){
            int v=order[i];
            unsigned n=0;
            for(int u:order) if(adj[v][u] && depth[u]+1==depth[v]){
                seed=1664525u*seed+1013904223u;
                if((seed>>8)%(++n)==0) choice[v]=u;
            }
        }
    visit(0,17);
    std::cout<<"total "<<nodes<<' '<<frontier<<' '<<remain<<'\n';
}
