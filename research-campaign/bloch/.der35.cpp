#include <complex>
#include <vector>
#include <algorithm>
#include <cmath>
#include <iostream>
#include <iomanip>
using namespace std;
using V=vector<double>;
using Z=complex<double>;
constexpr int K=170;
constexpr double R=.59,U=.45275855;
double xi=0;double gamma2=0,level2=.400;
double smoothing=1e-6;
double fun(const V&x,V&g){
  int n=x.size();
  double rho=.967,lam=x.back();
  if(!(rho>.61 && rho<.993 && lam>=-25. && lam<25.))return 100;
  gamma2=x[0];double c=1/pow(1-rho*rho,2)-1;
  double cost=1,ss=0,sk=0,d[K]={},h[K]={},y[K]={},tmp=R*R;
  g.assign(n,0);
  for(int k=2;k<K;k++,tmp*=R){
    d[k]=k%2==1?0.:(k%4?1.:-1.)*tmp/(k+1);
    h[k]=(1.-k)*tmp*(cos(k*M_PI/2)-xi*k*sin(k*M_PI/2))+lam*d[k]+gamma2*(1-k*sin(k*M_PI/2))*tmp/(k+1);
  }
  for(int i=1;i<n-1;i+=4){
    Z z(x[i],x[i+1]),w(x[i+2],x[i+3]),p=w*z;
    double a=norm(z),b=sqrt(norm(w)+smoothing*smoothing);
    if(a>=rho*rho*.962*.962)return 100;
    cost+=b/(1-a)-real(w);
    g[i]=2*b*real(z)/pow(1-a,2);g[i+1]=2*b*imag(z)/pow(1-a,2);
    g[i+2]=real(w)/(b*(1-a))-1;g[i+3]=imag(w)/(b*(1-a));
    for(int k=2;k<K;k++){
      p*=z;
      h[k]-=real(p);
    }
  }
  double power=1/pow(rho,6);
  for(int k=3;k<K;k++,power/=rho*rho){
    y[k]=h[k]*power;
    ss+=y[k]*h[k];sk+=y[k]*h[k]*k;
  }
  double root=sqrt(ss*c),e=sqrt(h[2]*h[2]+smoothing*smoothing);
  g[0]=0;
  y[2]=h[2]/e;
  for(int k=3;k<K;k++)y[k]*=c/root;
  for(int k=2;k<K;k++)g[n-1]+=d[k]*y[k];
  for(int i=1;i<n-1;i+=4){
    Z z(x[i],x[i+1]),w(x[i+2],x[i+3]),p=z;
    Z dx{},da{};
    for(int k=2;k<K;k++){
      dx-=p*(k*y[k]);
      p*=z;
      da-=p*y[k];
    }
    dx*=w;
    g[i]+=real(dx);g[i+1]-=imag(dx);g[i+2]+=real(da);g[i+3]-=imag(da);
  }
  for(auto &a:g)a*=R;
  g[n-1]+=U-R;
  g[0]=R-level2;
  tmp=R*R;for(int k=2;k<K;k++,tmp*=R)g[0]+=R*y[k]*(1-k*sin(k*M_PI/2))*tmp/(k+1);
  return R*(cost+root+e)+lam*(U-R)+gamma2*(R-level2);
}
double dot(const V&a,const V&b){
  double sum=0;for(unsigned j=0;j<a.size();j++)sum+=a[j]*b[j];return sum;
}
void optimize(V&x,int iter){
  int n=x.size();
  vector<V>H(n,V(n));for(int i=0;i<n;i++)H[i][i]=1.;
  V g(n),h(n),y(n),z(n),p(n),q(n);
  double f=fun(x,g);
  for(int k=0;k<iter;k++){
    for(int i=0;i<n;i++)p[i]=-dot(H[i],g);
    double t=1.,df=dot(g,p),v;
    for(;;){
      for(int i=0;i<n;i++)y[i]=x[i]+t*p[i];
      v=fun(y,h);if(v<f+t*df*1e-4)break;t*=.5;if(t<1e-20)return;
    }
    for(int i=0;i<n;i++){p[i]*=t;z[i]=h[i]-g[i];}
    for(int i=0;i<n;i++)q[i]=dot(H[i],z);
    double a=dot(p,z),b=dot(q,z);
    if(a>1e-24){
      for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        H[i][j]+=(1+b/a)*p[i]*p[j]/a-(p[i]*q[j]+p[j]*q[i])/a;
    }
    x=y;g=h;f=v;
  }
}
int main(){
 V x; double a;
 while(cin>>a)x.push_back(a*1e-6);
 for (int gi=0;gi<=1;gi++){xi=.003*gi;level2=.455; for(int i=0;i<2;i++){
   V g;
   smoothing=pow(.1,6+2*i);
   optimize(x,1300);if(!i)continue;
   cout<<gamma2<<" "<<setprecision(10)<<fun(x,g);for(double y:x)cout<<" "<<(y*1e6);cout<<endl;
 }
}
}