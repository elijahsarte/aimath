"""OpenAI Codex. Exhaust all small class-incidence totals by dynamic programming."""
from balanced_slots import simple,binary,product
from itertools import combinations

def parts(n,t=1):
    if not n:yield ()
    for i in range(t,n+1):
        for rest in parts(n-i,i):yield (i,)+rest

def labels(P):
    return tuple(i for i,n in enumerate(P)for _ in range(n))

def totals(length,pairs):
    found={(0,)*length}
    for i,j in pairs:
        found|={tuple(v+(k==i)+(k==j)for k,v in enumerate(z))for z in found}
    return found

def run():
    yes=no=0
    for n in range(2,8):
        for P in parts(n):
            if len(P)>4:continue
            feasible=totals(len(P),combinations(labels(P),2))
            for x in product(*(range((n-1)*s+1)for s in P)):
                assert simple(P,x)==(x in feasible)
                yes+=x in feasible
                no+=x not in feasible
    print('simple',yes,no)
    yes=no=0
    for n,m in product(range(1,6),repeat=2):
        for P,Q in product(parts(n),parts(m)):
            if len(P)+len(Q)>5:continue
            feasible=totals(len(P)+len(Q),product(labels(P),(len(P)+j for j in labels(Q))))
            for x in product(*(range(m*s+1)for s in P),*(range(n*s+1)for s in Q)):
                assert binary(P,x[:len(P)],Q,x[len(P):])==(x in feasible)
                yes+=x in feasible
                no+=x not in feasible
    print('binary',yes,no)
if __name__=='__main__':run()
