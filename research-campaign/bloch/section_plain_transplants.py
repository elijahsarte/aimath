"""Exact endpoint search over nearby stored unconditional support duals."""
from angular_threshold import STRIP_START, WITNESS
from bridge_cover import R, point_lower52, records, reprice
from fractions import Fraction as Q


def run(limit=128):
    target,_=WITNESS
    plain,conditional=records()
    endpoints=((Q(81,16000),Q(99999,100000)),
               (Q(1,1000),Q(99999,100000)))
    for key in endpoints:
        baseline=reprice(key,point_lower52(plain[key],R) if key in plain else Q(-1),
                         conditional.get(key),target,STRIP_START)
        donors=sorted(plain.items(),key=lambda kv:
                      (abs(kv[0][0]-key[0])+abs(kv[0][1]-key[1]),kv[0]))[:limit]
        values=[]
        for donor,row in donors:
            candidate=dict(row,t=str(key[0]),v=str(key[1]))
            values.append((point_lower52(candidate,R),donor,row))
        best=max(values,key=lambda x:x[0])
        print('Endpoint',tuple(map(str,key)),'baseline',float(baseline),
              'tested',len(values),'of',len(plain),'unconditional rows',flush=True)
        print('Best exact transplanted bound',float(best[0]),
              'margin to target',float(best[0]-target),
              'exact margin sign',best[0]>=target,flush=True)
        print('Donor',tuple(map(str,best[1])),'active rows',len(best[2]['dual']),
              'extra rows',len(best[2].get('extra',[])),
              'weight sum',str(sum(Q(w) for _,w in best[2]['dual'])),
              'largest multipliers',sorted(best[2]['dual'],key=lambda z:Q(z[1]),
                                            reverse=True)[:5],flush=True)


if __name__=='__main__':
    run()
