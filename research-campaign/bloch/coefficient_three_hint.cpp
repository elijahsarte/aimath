// OpenAI Codex. Exploratory support exchange for the third derivative coefficient.
// Only nonnegative dual weights and sample locations will be used by Python.
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdio>

using R = long double;
using C = std::complex<R>;
constexpr int n = 48;
constexpr R pi = 3.141592653589793238462643383L;
constexpr R scale = .58L;
using Row = std::array<R,n>;
struct Support {
    R r = 0, theta = 0;
    C eta = 0;
};
int main(){
    Row inv[n]{}, rhs{}, value{}, mix{};
    Support list[n];
    for(int j=0;j<n;j++){
        inv[j][j]=1;
        rhs[j]=1.36L*(3*j+5)*std::pow(scale,j+1);
    }
    for(int it=0;it<3000;it++){
        for(int j=0;j<n;j++){
            value[j]=0;
            for(int k=0;k<n;k++) value[j]+=inv[j][k]*rhs[k];
        }
        R gap = 0, cost=0;
        Row cut{};
        Support at;
        for(int j=0;j<n;j++){
            if(std::abs(value[j])>1.36L*(3*j+5)*std::pow(scale,j+1)+gap){
                cost=1.36L*(3*j+5)*std::pow(scale,j+1);
                gap=std::abs(value[j])-cost;
                cut.fill(0); cut[j]=std::copysign(1.L,value[j]);
            }
        }
        for(int i=36;i<=89;i++){
            R r=i/100.L, cap=1/(1-r*r);
            for(int j=0;j<=72;j++){
                R th=pi*j/72;
                C q=std::polar(r*r*r/scale,th), p=0;
                for(int l=n-1;l>=0;l--)p=(p+value[l])*q;
                p+=1;
                if(std::norm(p)>(gap+cap)*(gap+cap)){
                    gap=std::abs(p)-cap;
                    C phase=std::conj(p)/std::abs(p);
                    at={r,th,phase};
                    cost=cap-phase.real();
                    for(int l=0;l<n;l++) {
                        phase*=q;
                        cut[l]=phase.real();
                    }
                }
            }
        }
        if(it%100==0 || gap<1e-6L) std::fprintf(stderr,"%d %.12Lf %.9Lf\n",it,value[0]/scale,gap);
        if(gap<1e-6L || value[0]/scale<3.25L || it==2999){
            for(int j=0;j<n;j++) if(list[j].r>0 && inv[0][j]>0)
                std::printf("%.18Lf %.18Lf %.18Lf %.18Lf %.18Lf\n",list[j].r,list[j].theta,list[j].eta.real(),list[j].eta.imag(),inv[0][j]/scale);
            break;
        }
        int pos=-1;
        R best=1e40L;
        for(int j=0;j<n;j++){
            mix[j]=0;
            for(int k=0;k<n;k++) mix[j]+=cut[k]*inv[k][j];
            if(mix[j]>1e-14L && inv[0][j]/mix[j]<best){
                best=inv[0][j]/mix[j];pos=j;
            }
        }
        if(pos<0) return 2;
        for(int j=0;j<n;j++){
            inv[j][pos]/=mix[pos];
            for(int k=0;k<n;k++) if(k!=pos) inv[j][k]-=inv[j][pos]*mix[k];
        }
        rhs[pos]=cost;list[pos]=at;
    }
}
