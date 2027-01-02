"""OpenAI Codex. Early orbit comparisons with independent raw enumeration."""
from fourteen_orbits import run,Path,sys

def specialize(source):
    def substitute(old,new):
        nonlocal source
        assert source.count(old)==1
        source=source.replace(old,new)
    source='#include <unordered_map>\n'+source
    code=Path(__file__).with_name('prefix.inc').read_text()
    substitute('    void record',code+'    void record')
    substitute('if(i==n) {record(bits);return;}','''if(i && !canonical(i,bits)) {
            totals[0]+=count(i);
            return;
        }
        if(i==n) {record(bits);return;}''')
    substitute('if (x<bits) return;', '''// Reverse lexicographic significance for row order.
            U diff=x^bits;
            assert(!diff || ((diff & -diff) & x));''')
    substitute('assert(fixed &&','assert(fixed==live[n].size());\n        assert(fixed &&')
    substitute('s.visit(0,0);','''for(int i=1;i<=n;++i)
        s.boundary[i]=s.boundary[i-1]+n-i;
    for(unsigned g=0;g<s.action.size();++g) s.live[0].push_back({g,0});
    s.visit(0,0);''')
    return source

if __name__=='__main__':
    run(tuple(map(int,sys.argv[1])),list(map(int,sys.argv[2:])),specialize)
