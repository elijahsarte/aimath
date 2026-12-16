"""OpenAI Codex. Filter candidate images by the intertwining relation."""
from core_four import refinements,passed,images,moments,Counter
from cone_four import feasible


def admissible(K,L,opt):
    viable={}
    for (b,v),cols in opt.items():
        good=[]
        for z in cols:
            possible=True
            for i,row in enumerate(L[:-1]):
                c=K[i][3]-v+sum(x*y for x,y in zip(row[:-1],z))
                if abs(c)>b+row[-1]:
                    possible=False
                    break
            if possible:good.append(z)
        if not good:return None
        viable[b,v]=good
    return viable
