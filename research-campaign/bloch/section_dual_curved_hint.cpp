// OpenAI Codex. Floating search only. Exact replay is in Python.
#include <algorithm>
#include <iostream>
#include <cmath>
#include <vector>
#include <numeric>
using namespace std;
using V=vector<double>;
double dot(const V& x,const V& y) {
    return inner_product(x.begin(),x.end(),y.begin(),0.);
}
int main(){
    int n,m,rounds;
    double rho;
    if(!(cin>>n>>m>>rounds>>rho))return 1;
    double cap=1/pow(1-rho*rho,2)-1;
    V r(2*m), b(m), w(m), cost(n), x(n), init(n);
    vector<V> A(n,V(2*m));
    // The input residual is pre-cancelled at the three balanced masses.
    for(int j=0;j<m;j++){
        cin>>r[2*j]>>r[2*j+1]>>b[j];
        w[j]=pow(rho,2*j+4);
    }
    for(int i=0;i<n;i++){
        cin>>init[i]>>x[i]>>cost[i];
        for(double& t:A[i])cin>>t;
    }
    if(!cin)return 2;
    auto residual=[&](const V& y){
        V s=r;
        for(int i=0;i<n;i++)if(y[i]!=0)
            for(int k=0;k<2*m;k++)s[k]+=y[i]*A[i][k];
        return s;
    };
    double tau;
    V g(2*m),h(m),norm2(m);
    auto evaluate=[&](const V& y){
        auto s=residual(y);
        for(int j=0;j<m;j++)norm2[j]=s[2*j]*s[2*j]+s[2*j+1]*s[2*j+1];
        double lo=0,hi=1;
        for(int it=0;it<75;it++){
            double mid=(lo+hi)/2,sum=0;
            for(int j=0;j<m;j++)sum+=min(b[j]*b[j]*w[j],norm2[j]/(mid*mid*w[j]));
            if(sum>cap)lo=mid;else hi=mid;
        }
        tau=hi;
        double val=dot(y,cost)+tau*cap/2;
        for(int j=0;j<m;j++){
            h[j]=min(1/(tau*w[j]),b[j]/sqrt(norm2[j]+1e-100));
            g[2*j]=h[j]*s[2*j];g[2*j+1]=h[j]*s[2*j+1];
            val+=norm2[j]*h[j]*(1-tau*w[j]*h[j]/2);
        }
        return val;
    };
    double reg=1e-5;
    for(int t=0;t<rounds;t++){
        double before=evaluate(x);
        V grad(n);
        vector<int> active,others;
        for(int i=0;i<n;i++){
            grad[i]=cost[i]+dot(A[i],g);
            if(x[i]>-init[i])active.push_back(i);
            else if(grad[i]<-1e-12)others.push_back(i);
        }
        sort(others.begin(),others.end(),[&](int i,int j){return grad[i]<grad[j];});
        active.insert(active.end(),others.begin(),others.begin()+min(12,int(others.size())));
        int L=active.size();
        vector<V> H(L,V(L));
        V cross(L);
        double denom=1e-18;
        for(int j=0;j<m;j++)if(h[j]*tau*w[j]>.99999999)
            denom+=tau*w[j]*(g[2*j]*g[2*j]+g[2*j+1]*g[2*j+1]);
        for(int a=0;a<L;a++){
            int i=active[a]; V ha(2*m);
            for(int j=0;j<m;j++){
                double v=A[i][2*j]*g[2*j]+A[i][2*j+1]*g[2*j+1];
                if(h[j]*tau*w[j]>.99999999){cross[a]+=v;v=0;}
                else v/=b[j]*b[j];
                for(int k=2*j;k<2*j+2;k++)ha[k]=h[j]*(A[i][k]-v*g[k]);
            }
            for(int z=0;z<=a;z++)H[a][z]=H[z][a]=dot(ha,A[active[z]])-cross[a]*cross[z]/denom;
            H[a][a]+=reg;
        }
        // Bound-constrained quadratic subproblem by projected coordinate updates.
        V d(L),p(L);
        for(int a=0;a<L;a++)p[a]=grad[active[a]];
        for(int sweep=0;sweep<10;sweep++){
            for(int z=0;z<L;z++){
                int a=(sweep%2?L-z-1:z),i=active[a];
                double next=max(-init[i]-x[i],d[a]-p[a]/H[a][a]);
                double delta=next-d[a];d[a]=next;
                if(delta)for(int j=0;j<L;j++)p[j]+=delta*H[a][j];
            }
        }
        // Resolve ill-conditioned neighboring sample directions together.
        for(int pass=0;pass<12;pass++){
            vector<int> F;
            for(int a=0;a<L;a++)if(d[a]>-init[active[a]]-x[active[a]])F.push_back(a);
            int M=F.size();
            vector<V> C(M,V(M));
            V z(M);
            for(int a=0;a<M;a++){
                z[a]=-p[F[a]];
                for(int j=0;j<=a;j++){
                    double val=H[F[a]][F[j]];
                    for(int k=0;k<j;k++)val-=C[a][k]*C[j][k];
                    if(j==a){C[a][a]=sqrt(max(reg*1e-3,val));z[a]/=C[a][a];}
                    else{C[a][j]=val/C[j][j];z[a]-=C[a][j]*z[j];}
                }
            }
            double alpha=1;
            int hit=-1;
            for(int a=M-1;a>=0;a--){
                for(int j=a+1;j<M;j++)z[a]-=C[j][a]*z[j];
                z[a]/=C[a][a];
                int i=active[F[a]];
                if(z[a]<0 && alpha*(-z[a])>init[i]+x[i]+d[F[a]]){
                    alpha=(init[i]+x[i]+d[F[a]])/(-z[a]);hit=F[a];
                }
            }
            for(int a=0;a<M;a++){
                d[F[a]]+=alpha*z[a];
                for(int j=0;j<L;j++)p[j]+=alpha*z[a]*H[F[a]][j];
            }
            if(hit<0)break;
            d[hit]=-init[active[hit]]-x[active[hit]];
        }
        bool accepted=false;
        for(double step=1;step>1e-8;step*=.5){
            V y=x;
            for(int a=0;a<L;a++){
                int i=active[a]; y[i]=max(-init[i],x[i]+step*d[a]);
            }
            if(evaluate(y)<before){
                accepted=true;x=y;
                reg=max(1e-11,min(1e-3,reg*(step<.125?2.:.85)));
                break;
            }
        }
        if(!accepted)break;
    }
    for(int i=0;i<n;i++)cout<<llround(x[i]*1e12)<<'\n';
}
