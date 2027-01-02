#include <complex>
#include <vector>
#include <cmath>
#include <algorithm>
#include <iostream>
#include <iomanip>
using namespace std;
using V=vector<double>;
using Z=complex<double>;
constexpr int K=125;
constexpr double R=.59,S=.45275855;
double smoothing=1e-7,T=.45,J=2.05,theta=.1;
double fun(const V&x,V&g){
 int n=x.size();double rho=.97,lam=x[0],mu=x[1],nu=x[2],c=1/pow(1-rho*rho,2)-1;
 if(abs(lam)>500||abs(mu)>25||abs(nu)>50)return 100;
 double cost=1,ss=0,d[K],e[K],f[K],r=R*R;
 Z h[K],y[K];
 g.assign(n,0);
 for(int k=2;k<K;k++,r*=R){
  double a=cos(M_PI*k/2),b=sin(M_PI*k/2);
  d[k]=-a*r/(k+1);
  e[k]=-(1-k*b)*r/(k+1);
  f[k]=(1.-k)*a*r;
  h[k]=(1.-k)*r*polar(1.,theta*k)+lam*d[k]+mu*e[k]+nu*f[k];
 }
 for(int i=3;i<n;i+=4){
  Z z(x[i],x[i+1]),w(x[i+2],x[i+3]),p=w*z;
  double a=norm(z),b=sqrt(norm(w)+smoothing*smoothing);
  if(a>=rho*rho*.966*.966)return 100;
  cost+=b/(1-a)-real(w);
  g[i]=2*b*real(z)/pow(1-a,2);g[i+1]=2*b*imag(z)/pow(1-a,2);
  g[i+2]=real(w)/(b*(1-a))-1;g[i+3]=imag(w)/(b*(1-a));
  for(int k=2;k<K;k++){
   p*=z;
   h[k]-=p;
  }
 }
 double power=1/pow(rho,6);
 for(int k=3;k<K;k++,power/=rho*rho){
  y[k]=conj(h[k])*power;
  ss+=norm(h[k])*power;
 }
 double root=sqrt(ss*c),err=sqrt(norm(h[2])+smoothing*smoothing);
 y[2]=conj(h[2])/err;
 for(int k=3;k<K;k++)y[k]*=c/root;
 for(int k=2;k<K;k++){
  g[0]+=d[k]*real(y[k]);g[1]+=e[k]*real(y[k]);g[2]+=f[k]*real(y[k]);
 }
 for(int i=3;i<n;i+=4){
  Z z(x[i],x[i+1]),w(x[i+2],x[i+3]),p=z;
  Z dx{},da{};
  for(int k=2;k<K;k++){
   dx-=p*(double(k)*y[k]);
   p*=z;
   da-=p*y[k];
  }
  dx*=w;
  g[i]+=real(dx);g[i+1]-=imag(dx);g[i+2]+=real(da);g[i+3]-=imag(da);
 }
 for(auto &a:g)a*=R;
 g[0]+=S-R;g[1]+=T-R;g[2]=0;
 return R*(cost+root+err)+lam*(S-R)+mu*(T-R)+nu*(R-J);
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
 V x;double a;
 while(cin>>a)x.push_back(a*1e-9);
 x[2]=0;for(int j=0;j<7;j++){
  double d=2*atan(.025*j);
  if (j)for(int k=3;k<x.size();k+=4){
      Z z=Z(x[k],x[k+1])*polar(1.,d-theta);
      x[k]=real(z);x[k+1]=imag(z);
  }
  theta=d;
  V g;
  smoothing=1e-6;
  optimize(x,900);smoothing=1e-8;optimize(x,600);
  cout<<setprecision(11)<<theta<<" "<<fun(x,g);for(auto y:x)cout<<" "<<y*1e9;cout<<endl;
 }
}
