#include<bits/stdc++.h>
using namespace std;
using C=complex<double>;
const int MAX=20;
int n;
double alpha,rate,W,beta1,inv;
double cuts[]={0,.035,.090,.133,.197,.270,.322,.43,.535,.63,.72,.79,.818,.845,.87,.89,.91,.935,1};
double radii[]={.965,.925,.8,.67,.56,.48,.4,.32,.25,.195,.15,.11,.09,.08,.05,.025,.01,.005};
double e(double s,double t){return log(beta1/4)+alpha*log(W)+s*log(t)+(1+s)*log(1+s)+(s<1?(1-s)*log(1-s):0);}
struct row{double x;C y[MAX]; int k;};
vector<row> data1;
void project(double a){
 data1.clear();
 double sc[MAX],B[MAX]={},den=1,sum=1;
 for (int i=0;i<=n;i++)sc[i]=pow(0.21,i);
 int z;
 for(int k=0;k<18;k++){
  double t=k==3&&a>=1.68?.72:radii[k];
  double d=.0004,R=1/t+t+d;
  double cost=log(rate)-max(e(cuts[k],t),e(cuts[k+1],t));
  double L=exp(cost/alpha),theta=n*(2*alpha-1)/(1-alpha);
  double aa=(a-d)*(a-d),b=.35*t,u=t<.75?1.5:t<.85?1.25:1,v=u*b/(3*t*t);
  double h=min(R,sqrt(v*v+2/(u*t*t)+(1-1/u)*R*R/2-aa/2+2*sqrt((4-aa)/3*(1+b*b*(aa/4+.6)))+2*u*(1+b*b*(R*R/4+.6/t/t))/(3*t*t))-v);
  auto site=[&](C w){
    row s; s.k=k;
    s.x=pow(abs(w)/L,n)*(1+theta*.5*(norm(w)/(L*L)-1));
    C r=1; double m=1;
    for(int j=1;j<=n;j++){r*=w; m*=-inv; s.y[j]=s.x*(r-m)*sc[j];}
    data1.push_back(s);
  };
  auto add=[&](double R,double h,int n1){
    h=min(h,R);double edge=sqrt(max(0.,R*R-h*h)),ang=asin(h/R);
    for(int i=0;i<=n1;i++){
     site(-a+polar(R,ang*i/n1));site(-a-polar(R,ang*i/n1));
    }
    if(edge>0)for(int i=-n1;i<=n1;i++)site(C(-a+edge*i/n1,h));
  };
  double top=R;
  if(t>.5&&a>.05){
   for(double delta:{.004,.01,.017,.025,.036,.05,.068,.085,.1,.115,.13,.15,.17,.19,.21,.24,.28}){
    double q=(1+t)*(1+t)/(4*t), bound=1e20;
    for(double div:{2,3,4,5,6,8,10,15,20,30,50})bound=min(bound,(q*div+.13)*delta+1.5/div+(q*log(div)+.13*(1-1/div))/(q*div+.13));
    double newh=bound*top/(a-d);
    if(newh>=min(h,top))break;
    add(top,newh,18);top=R-delta;
   }
  }
  add(top,h,35);
 }
 double H[MAX][MAX]={},best=1e30,saved[MAX]={},bn=0,init;
 for(int i=1;i<=n;i++)H[i][i]=1e5;
 vector<int> idx;
 int who=-1;
 for (int it=0;it<2700;it++){
   double rec=-1; int id=0; C v;
   bool all=it%40==0;
   auto visit=[&](int l){
     auto &s=data1[l];C u=s.x;
     for(int j=1;j<=n;j++)u+=s.y[j]*B[j];
     double cost=norm(u);
     if(cost>rec) rec=cost,id=l,v=u;
   };
   if(!all)for(int i:idx)visit(i);
   if(all||rec<best){
      for(int i=0;i<data1.size();i++)visit(i);
      if(find(idx.begin(),idx.end(),id)==idx.end())idx.push_back(id);
      if(rec<best){
        best=rec;who=data1[id].k;
        init=1; for(int j=1;j<=n;j++)init-=B[j]*sc[j]*pow(-inv,j);
        bn=0; for(int j=1;j<=n;j++)saved[j]=B[j]*sc[j]/init,bn+=abs(saved[j]);
      }
   }
   double g[MAX],hd[MAX]={},dol=0;
   for(int j=1;j<=n;j++)g[j]=real(conj(v)*data1[id].y[j]);
   for(int i=1;i<=n;i++){for(int j=1;j<=n;j++)hd[i]+=H[i][j]*g[j];dol+=hd[i]*g[i];}
   if(dol<=0)break;
   for(int i=1;i<=n;i++){
     B[i]-=hd[i]/((n+1)*sqrt(dol));
     for(int j=1;j<=n;j++)H[i][j]=(H[i][j]-2*hd[i]*hd[j]/((n+1)*dol))*n*n/(n*n-1);
   }
 }
 cout<<a<<" "<<sqrt(best)<<" "<<who<<" "<<bn<<" "<<1/init<<" [";
 for(int j=1;j<=n;j++)cout<<llround(saved[j]*1e14)<<(j==n?"]":", ");
 cout<<endl;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);alpha=atof(argv[2]);rate=atof(argv[3]);double u=atof(argv[4]); W=u*(1+u);beta1=(1+u)/u;inv=1/W;
 for(int i=5;i<argc;i++)project(atof(argv[i]));
}
