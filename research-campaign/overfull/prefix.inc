// OpenAI Codex. Compare edges in row order, least significant first.
// At depth d, only bits < boundary[d] are known. Keep each comparison
// at its first undecided bit. A strict win never needs checking again.
struct Pending { unsigned index, pos; };
std::vector<Pending> live[12];
int boundary[12]{};
std::unordered_map<U,U> memo;
bool canonical(int d,U bits) {
    auto &next=live[d];
    next.clear();
    const U end=U(1)<<boundary[d];
    for(auto test:live[d-1]) {
        const auto &p=action[test.index];
        unsigned k=test.pos;
        while(k<unsigned(boundary[d]) && p[k]<end) {
            bool old=(bits>>k)&1, other=(bits&p[k])!=0;
            if(old!=other) {
                if(old) return false;
                break;
            }
            ++k;
        }
        if(k==unsigned(boundary[d]) || p[k]>=end)
            next.push_back({test.index,k});
    }
    return true;
}
// Independent labeled completion count on rejected prefixes, memoized
// by a histogram in base 16 (at most eleven vertices per degree).
U count(int d) {
    if(d==n) return 1;
    U key=0;
    for(int j=d;j<n;++j) {
        if(degree[j]<0 || degree[j]>=n-d) return 0;
        key+=U(1)<<(4*degree[j]);
    }
    auto it=memo.find(key);
    if(it!=memo.end()) return it->second;
    U sum=fill(d,d+1,degree[d]);
    memo.emplace(key,sum);
    return sum;
}
U fill(int d,int j,int left) {
    if(!left) return count(d+1);
    U sum=0;
    for(;j+left<=n;++j) if(degree[j]) {
        --degree[j];
        sum+=fill(d,j+1,left-1);
        ++degree[j];
    }
    return sum;
}
