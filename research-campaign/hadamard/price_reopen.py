"""OpenAI Codex. Incremental exact Schur screens on disjoint unfinished subtrees."""
from price_extend import run,visit,positive,Counter
from price_bracket import build,c_int
from price_residues import build as residues
from price_tail import determinant,tails,isqrt

def pass_levels(c,levels):
    assert __debug__
    assert (c,levels[0]) in (((0,4,3,14),9677000),((1,3,2,15),9708000))
    bracket=build()
    reject=residues()
    keep=[]
    reported=[]
    for stage,t in enumerate(levels):
        counts=Counter()
        pending=keep
        keep=[]
        def prune(d,edges,target):
            n=len(edges)
            assert len(d)==23 and all(0<=i<23 and 0<=j<23 and i!=j for i,j in edges)
            assert sum(d)==2*(30-n) and target==t
            answer=bracket((c_int*23)(*d),(c_int*(2*n))(*(v for e in edges for v in e)),n,t)
            assert answer in (-1,0,1)
            if answer<0 or (answer==0 and not positive(d,edges,t)):return False
            a=list(d)
            for i,j in edges:
                a[i]+=1
                a[j]+=1
            assert Counter(a)==Counter({i:x for i,x in enumerate(c+(2,)) if x})
            keep.append((a,edges))
            return True
        def terminal(a,d,edges):
            act=[i for i,x in enumerate(d) if x]
            n=len(act)
            assert n%2==0 and all(a[i]==d[i]==3 for i in act)
            counts[n]+=1
            if not stage:return True
            if n==0:
                assert len(edges)==len({tuple(sorted(e)) for e in edges})==30
                w=reject((c_int*60)(*(v for e in edges for v in e)))
                if w:
                    p,z=divmod(w,1000)
                    assert p>1 and z<p and all(i*i%p!=z for i in range(p))
                    return True
                counts['direct']+=1
            factors=tails(n)
            if not factors:return True
            def join(tail):
                return edges+[(act[i],act[j]) for i,j in tail]
            ref=next(iter(factors))
            base=determinant(join(factors[ref]))
            for factor,tail in factors.items():
                value,rem=divmod(base*factor,ref)
                assert not rem and value>0
                if isqrt(value)**2==value:
                    assert determinant(join(tail))==value
                    raise AssertionError((t,value,join(tail)))
            return True
        if not stage:
            assert run(c,t,prune=prune,exhaust=True,tail=terminal)[0]
            expect={9677000:(324,[37289,2799,242,24,3,1]),9708000:(240,[40392,3074,271,28,4,1])}
            assert (len(keep),[counts[i] for i in range(0,12,2)])==expect[t]
            assert set(counts)==set(range(0,12,2))
        else:
            assert levels[stage-1]<t
            for a,edges in pending:
                assert visit(a,edges,t,Counter(),exhaust=True,prune=prune,tail=terminal)
        print('screen',c,t,len(keep),counts,flush=True)
        reported.append((len(keep),counts))
    return reported

if __name__=='__main__':
    assert __debug__
    first=pass_levels((0,4,3,14),(9677000,9680000))
    assert first[1:]==[(1175,Counter({0:3723,2:348,4:37,6:6,8:2}))]
    second=pass_levels((1,3,2,15),(9708000,9710000,9715000))
    assert second[1:]==[(252,Counter({0:3378,2:304,4:33,6:5,8:1,'direct':12})),
                       (281,Counter())]
