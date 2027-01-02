"""OpenAI Codex. Opposite-label checks and typed wedge statistics on saved lists."""
from walk_even import inputs,contents,Counter
from shape_five import label_edge_test, known_degree_case
from moment_four import rowok,colok,spectra
from dual_four import dual_profiles
from projected_pair28 import compute,filtered
from wedge34 import wedge
import json


def options(r,K,vs,L,m):
    weighted=sum(n*K[i][3]*K[j][3] for i,row in enumerate(L) for j,n in enumerate(row))
    groups=[(t,d,w,u,d) for t,d,w,u in K]
    data,delta=compute(K,L)
    for v in vs:
        for col in dual_profiles(m,r,v,weighted):
            if known_degree_case(col) or not label_edge_test(r,col):continue
            w=tuple(sorted((d,u) for u,d in col))
            if not colok(r,w) or not rowok(groups,L,spectra(w)):continue
            if filtered(w,data,delta):yield w


def audit(m):
    data=list(inputs(m))
    tally=Counter()
    for idx,L,rows in json.loads(contents(m)):
        r,K,b,vs=data[idx]
        types=[i for i,(t,*_) in enumerate(K)for _ in range(t)]
        choices=list(options(r,K,vs,L,m))
        allspec=[spectra(w)for w in choices]
        for row in rows:
            need=[((K[j][1],K[j][3]),sum(K[k][3]for k in z))for j,z in zip(types,row)]
            test=any(all(a in spec[key] for key,a in need) for spec in allspec)
            t=wedge(types,row)
            tally[idx,'all']+=1
            tally[idx,'dual']+=int(test)
            tally[idx,'record']+=int(test and t>=2)
        print(idx,len(choices),tally[idx,'all'],tally[idx,'dual'],tally[idx,'record'],flush=True)
    print(tally)


if __name__=='__main__':audit(30)
