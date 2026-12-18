// OpenAI Codex. Division-free symmetric Schur elimination on the cell DAG.
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <array>
using namespace std;
using U = uint64_t;
using S = uint32_t;
constexpr U P = 2147483647;
constexpr int N=23;
struct Mat { S a[N][N]; };
struct Step {
    int next, d;
    int order[N], selected[3];
};
struct Node {
    int n;
    vector<Step> edges;
};
vector<Node> dag;
// Record every unresolved prefix. The Python oracle separately checks its leaves.
vector<U> sizes;
int path[N], label;
void report(int depth) {
    cout<<"check "<<label;
    for(int i=0;i<depth;i++)cout<<" "<<path[i];
    cout<<endl;
}
inline S update(U x,U y,U b,U c) {
    return (x*y+P*P-b*c)%P;
}
U visit(const Mat &A,int node,S unit,int depth) {
    int n=dag[node].n;
    if(!n)return 1;
    U count=0;
    const U x=A.a[0][0];
    assert(unit);
    if(!x) {report(depth);return sizes[node];}
    const S first=x*unit%P;
    int position=0;
    for(auto &step:dag[node].edges) {
        path[depth]=position++;
        bool partial=false;
        Mat B;
        S b[N];
        for(int j=1;j<n;++j)b[j]=A.a[0][j];
        for(int j=0;j<step.d;++j) {
            int k=step.selected[j];
            b[k]=(b[k]+23ULL*unit)%P;
        }
        for(int i=0;i<n-1;++i) {
            int k=step.order[i];
            for(int j=0;j<=i;++j) {
                int l=step.order[j];
                B.a[i][j]=B.a[j][i]=update(x,A.a[k][l],b[k],b[l]);
            }
        }
        S scale=first;
        for(int h=n-2;h>=dag[step.next].n;--h) {
            U pivot=B.a[h][h];
            if(!pivot){report(depth+1);partial=true;break;}
            scale=(scale*pivot)%P;
            for(int i=0;i<h;++i)for(int j=0;j<=i;++j)
                B.a[i][j]=B.a[j][i]=update(pivot,B.a[i][j],B.a[h][i],B.a[h][j]);
        }
        count+=partial?sizes[step.next]:visit(B,step.next,scale,depth+1);
    }
    return count;
}
int main() {
    int total;
    cin>>total;
    dag.resize(total);
    for(int z=0;z<total;++z) {
        int n,t;
        cin>>n>>t;
        assert(n<=N && t>=0);
        auto &node=dag[z];
        node.n=n;
        node.edges.resize(t);
        sizes.push_back(n?0:1);
        for(auto &step:node.edges) {
            cin>>step.next>>step.d;
            assert(step.next<z && step.d>=1 && step.d<=3);
            sizes[z]+=sizes[step.next];
            for(int i=0;i<step.d;++i)cin>>step.selected[i];
            for(int i=0;i<n-1;++i)cin>>step.order[i];
        }
    }
    int root;
    U expected;
    while(cin>>label>>root>>expected) {
        Mat A;
        for(int i=0;i<dag[root].n;++i)for(int j=0;j<dag[root].n;++j)
            cin>>A.a[i][j];
        assert(cin);
        assert(expected==sizes[root]);
        U count=visit(A,root,1,0);
        assert(count==expected);
        cout<<label<<" "<<count<<endl;
    }
}
