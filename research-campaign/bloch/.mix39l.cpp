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
double U=2,V2=1.5;double smoothing=1e-7,T=.447,J=2.035,theta=.1;
Z average[K],wit[K];
double fun(const V&x,V&g){
 int n=x.size();double rho=.967,lam=x[0],mu=x[1],nu=x[2],chi=x[3],c=1/pow(1-rho*rho,2)-1;
 if(abs(lam)>10000||abs(mu)>500||abs(nu)>200||abs(chi)>500)return 10000;
 double cost=1,ss=0,d[K],f[K],r=R*R;
 Z j1[K],h[K],y[K],e[K],m[K];
 g.assign(n,0);
 for(int k=2;k<K;k++,r*=R){
  double a=cos(M_PI*k/2),b=sin(M_PI*k/2);
  d[k]=-a*r/(k+1);
  e[k]=-(polar(1.,k*theta)-k*b*cos(theta)-Z(0,b*sin(theta)))*r/double(k+1);
  m[k]=-(Z(0,k)*polar(1.,k*theta)+k*b*sin(theta)-Z(0,b*cos(theta)))*r/double(k+1);
  f[k]=(1.-k)*(a-.0025*k*b)*r;
  Z avg=average[k];
  j1[k]=Z(0,k*d[k]);
  h[k]=chi*j1[k]+nu*m[k]+lam*d[k]+mu*e[k]+f[k]+avg*(1.-k)*r;
 }
 for(int i=4;i<n;i+=4){
  Z z(x[i],x[i+1]),w(x[i+2],x[i+3]),p=w*z;
  double a=norm(z),b=sqrt(norm(w)+smoothing*smoothing);
  if(a>=rho*rho*.985*.985)return 10000;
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
  wit[k]=y[k];g[3]+=real(j1[k]*y[k]);g[0]+=d[k]*real(y[k]);g[1]+=real(e[k]*y[k]);g[2]+=real(m[k]*y[k]);
 }
 for(int i=4;i<n;i+=4){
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
 g[0]+=S-R;g[1]+=T-R;g[2]+=.00055;
 return R*(cost+root+err)+lam*(S-R)+mu*(T-R)+nu*.00055+(U+V2)*R;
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
int main(int argc,char**argv){U=atof(argv[1]);V2=atof(argv[2]);
 V x;double a;
 while(cin>>a)x.push_back(a*1e-9);
 for(double d:{.095,.095,.095,.095,.095}) {
  theta=2*atan(d/2);
  for(int k=2;k<K;k++){ Z avg{};  for(int j=0;j<=20;j++){double z=j/20.; avg+=2*z*(U*polar(1.,z*theta*k)+V2*polar(1.,(z*theta+(1-z)*.232)*k))*double(j==0||j==20?1:(j%2==0?2:4))/60.;}
average[k]=avg;}
  V g;
  fun(x,g);
  vector<pair<double,Z>> pts;
  for(int i=20;i<=94;i+=2)for(int j=0;j<360;j++){
     Z z=polar(i*.01,j*M_PI/180.);
     Z p=0.;
     for(int k=K-1;k>=2;k--)p=(p+wit[k])*z;
     p=p*z+1.;
     double merit=abs(p)*(1.-norm(z))-1.;
     if(merit>0.)pts.emplace_back(merit,z);
  }
  sort(pts.begin(),pts.end(),[](auto&a,auto&b){return a.first>b.first;});
  int cnt=0;
  for(auto [merit,z]:pts){
    double d=1;
    for(int j=4;j<x.size();j+=4)d=min(d,abs(z-Z(x[j],x[j+1])));
    if(d<.06)continue;
    cerr<<"new "<<merit<<" "<<z<<endl;
    x.push_back(real(z));x.push_back(imag(z));x.push_back(0);x.push_back(0);
    if(++cnt>=4)break;
  }

  smoothing=2e-7;
  optimize(x,1300);smoothing=2e-9;optimize(x,1300);
  cout<<setprecision(11)<<theta<<" "<<fun(x,g);for(auto y:x)cout<<" "<<y*1e9;cout<<endl;
 }
}