// OpenAI Codex. Numerical proposal generator only. Python replays exact scores.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>
using namespace std;
struct C {
    double x, y;
    double norm() const { return sqrt(x*x+y*y); }
    double dot(C a) const { return x*a.x+y*a.y; }
    C shift(C a, double t) const { return {x+t*a.x,y+t*a.y}; }
};
int main() {
    int n, m, rounds;
    double rho;
    if (!(cin >> n >> m >> rounds >> rho)) return 1;
    vector<C> r(m);
    vector<double> box(m), omega(m), thr(m), weight(n), cost(n);
    vector<vector<C>> a(n, vector<C>(m));
    for (int j=0; j<m; j++) {
        cin >> r[j].x >> r[j].y >> box[j];
        omega[j] = pow(rho,2*j+4);
    }
    for (int i=0; i<n; i++) {
        cin >> weight[i] >> cost[i];
        for (C& c: a[i]) cin >> c.x >> c.y;
        for (int j=0; j<m; j++) r[j] = r[j].shift(a[i][j], weight[i]);
    }
    if (!cin) return 2;
    vector<double> old;
    vector<C> before;
    for (int step=0; step<rounds; step++) {
        if (step%4==0) { old=weight; before=r; }
        double lo=0, hi=1;
        for (int it=0; it<80; it++) {
            double mid=(lo+hi)/2, sum=0;
            for (int j=0; j<m; j++) {
                double v=min(box[j], r[j].norm()/(2*mid*omega[j]));
                sum += omega[j]*v*v;
            }
            if (sum > 1/pow(1-rho*rho,2)-1) lo=mid;
            else hi=mid;
        }
        for (int j=0; j<m; j++) thr[j]=2*hi*omega[j];
        for (int ii=0; ii<n; ii++) {
            int i=(step%2) ? n-1-ii : ii;
            auto derivative = [&](double t) {
                double value=cost[i];
                for (int j=0; j<m; j++) {
                    C z=r[j].shift(a[i][j],t);
                    value += z.dot(a[i][j])*min(box[j]/max(z.norm(),1e-100),1/thr[j]);
                }
                return value;
            };
            double left=-weight[i], right=1e-8;
            if (derivative(left)<0) {
                while (derivative(right)<0 && right<1) right*=2;
                for (int it=0; it<46; it++) {
                    double mid=(left+right)/2;
                    if (derivative(mid)<0) left=mid;
                    else right=mid;
                }
            }
            weight[i]+=left;
            for (int j=0; j<m; j++) r[j]=r[j].shift(a[i][j],left);
        }
        // Search along the last four sweeps as a joint feasible direction.
        if (step%4==3) {
            vector<C> delta(m);
            for (int j=0; j<m; j++) delta[j]=r[j].shift(before[j],-1);
            double linear=0, upper=16;
            for (int i=0; i<n; i++) {
                double d=weight[i]-old[i];
                if (d<0 && weight[i]>0) upper=min(upper,weight[i]/(-d));
                if (weight[i]>0) linear+=d*cost[i];
                else for(int j=0; j<m; j++) delta[j]=delta[j].shift(a[i][j],old[i]);
            }
            double lower=0;
            for (int k=0;k<40;k++) {
                double mid=(lower+upper)/2, slope=linear;
                for (int j=0;j<m;j++) {
                    C z=r[j].shift(delta[j],mid);
                    slope+=z.dot(delta[j])*min(box[j]/max(z.norm(),1e-100),1/thr[j]);
                }
                if (slope<0) lower=mid;
                else upper=mid;
            }
            for (int i=0;i<n;i++) if(weight[i]>0) weight[i]+=lower*(weight[i]-old[i]);
            for (int j=0;j<m;j++) r[j]=r[j].shift(delta[j],lower);
        }
    }
    for (double w: weight) cout << llround(w*1e18) << '\n';
}
