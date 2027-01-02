"""Incidence by flat centroid and source location."""
from strip_certs import step,ctr,n,S,zero,Q
paths=('12','202','0101','021','1020','1201','2120')
def move(V,i):
    z,s,o,b=V
    return *step(V[:3],i),b+n[(s+(-1)**o*i)%3]*((-1)**o)
def labels(records=None,words=None):
    d={}
    for r,path in enumerate(paths,1):
        for sign in (1,-1):
            V=zero,0,0,zero
            for i in path:
                V=move(V,int(i)*sign%3)
            assert abs(V[3].x)<=3*S and abs(V[3].y)<=2*S
            for side in (0,1):
                W=V
                word=[int(i)*sign%3 for i in path]
                for k in range(15):
                    U=zero,0,0
                    for i in reversed(word):U=step(U,i)
                    for j in range(3):
                        b=W[3]*n[j]
                        if b.x*b.x+3*b.y*b.y>65*S*S:continue
                        coord=(round(Q(2*b.x,S)),round(Q(2*b.y,S)))
                        assert abs(2*b.x-coord[0]*S)+2*b.e<S//2 and abs(2*b.y-coord[1]*S)+2*b.e<S//2
                        z=U[0]*n[j]
                        tx=round(Q(z.x*10**7,S));ty=round(Q(z.y*10**7,S))
                        assert (abs(z.x*10**7-tx*S)+z.e*10**7)*2<S
                        assert (abs(z.y*10**7-ty*S)+z.e*10**7)*2<S
                        l=d.setdefault((*coord,tx,ty),[set() for _ in range(3)])
                        l[j].add(sign*r)
                        if records is not None and (k or not side):
                            records.setdefault((*coord,tx,ty),[]).append((j,sign*r,W[:3]))
                            if words is not None:
                                words.setdefault((*coord,tx,ty),[]).append(tuple((i+j)%3 for i in word))
                    word.append(ctr(W[:3])[side])
                    W=move(W,word[-1])
    return d
if __name__=='__main__':
    from itertools import product
    all_s=set()
    for a in labels().values():
        for s in product(*(u|{0} for u in a)):
            t=tuple(sorted(s))
            all_s.add(min(t,tuple(sorted(-i for i in s))))
    print(sorted(all_s))
