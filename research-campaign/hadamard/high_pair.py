"""OpenAI Codex. Dual degree tests for near-cubic two-center profiles."""
from degree_label28 import inputs, survivors, degree_bounds, Counter
from label_pair28 import dual_profiles, known_degree_case, label_edge_test, rowok, spectra, colok
from joint_four import joint
from projected_pair28 import compute,filtered
from functools import lru_cache


@lru_cache(maxsize=2048)
def compatible(m,rows,vs,weighted):
    live=[]
    for v in vs:
        for col in dual_profiles(m,rows,v,weighted):
            if known_degree_case(col) or not label_edge_test(rows,col):continue
            w=tuple(sorted((d,u) for u,d in col))
            if colok(rows,w):live.append(w)
    return live


def initial(m,rows,K,vs,L,counts):
    weighted=sum(n*K[i][3]*K[j][3] for i,row in enumerate(L) for j,n in enumerate(row))
    groups=[(t,d,w,u,d) for t,d,w,u in K]
    for w in compatible(m,rows,vs,weighted):
        counts['col']+=1
        if not rowok(groups,L,spectra(w)):continue
        counts['row']+=1
        if not joint(m,rows,groups,L,w):continue
        counts['joint']+=1
        yield w


def screen(m,rows,K,budget,vs,counts):
    for L in survivors(K,budget,counts):
        ws=list(initial(m,rows,K,vs,L,counts))
        if not ws or not degree_bounds(K,L):continue
        counts['joint_matrices']+=1
        data,delta=compute(K,L)
        pairs=[w for w in ws if filtered(w,data,delta)]
        if pairs:
            counts['kept']+=1
            counts['pairs']+=len(pairs)
            yield L,pairs


def replay(m):
    total=Counter()
    for i,entry in enumerate(inputs(m)):
        counts=Counter()
        result=list(screen(m,*entry,counts))
        print(m,i,counts,flush=True)
        total.update(counts)
    print(m,total,flush=True)


if __name__=='__main__':
    import sys
    replay(int(sys.argv[1]))
