"""OpenAI Codex. Signed tensor interaction on mixed tiles."""
from face_credit import *
from local_price import L,U,M,paths
from strip_width import verify

@lru_cache(None)
def moments():
    records={}
    words={}
    lab=labels(records,words)
    pats=set()
    out=[]
    for key,recs in records.items():
        pats.update(product(*(a|{0} for a in lab[key])))
        if len(recs)<2:continue
        assert len(set(map(reduce,words[key])))==1
        assert len(recs)==len({j for j,_,_ in recs})
        p=tuple(next(iter(a),0) for a in lab[key])
        mass,G2=forms(recs[0])
        V=recs[0][2]
        high=sum(edge(V,l,256)[1] for l in range(3))/Q('6.283185307179')
        out.append((p,box(mass,high),G2))
    assert len(out)==78 and len(pats)==106
    return pats,out

def direct(weights):
    assert min(weights)>=0
    return signed_direct(weights)

def signed_direct(weights):
    pats,out=moments()
    for p in pats:
        s=[Q((1 if j>0 else -1)*weights[abs(j)],10**6) for j in p]
        shape,_=verify(s,R)
        # The float output is advisory. The exact comparison follows below.
        from strip_width import det, EDGES, S as Alg
        shear=matrix(s)
        A=[[I[i][j]+shear[i][j]-sum(v*v*R*(-d,c)[i]*(-d,c)[j] for v,(c,d) in zip(s,ROT))
            for j in range(2)] for i in range(2)]
        D=det(A)
        assert D.sign()>0 and sum(abs(a)+R*a*a for a in s)<Q('.04')
        P=Alg(1)
        for v in EDGES:
            P=P*sum(sum(A[i][j]*v[j] for j in range(2))**2 for i in range(2))
        assert P<=D**2,(p,shape)
        x,y,b=tensor(weights,p)
        assert (x+y).hi()<=Q('1.025')+1/Q('1.025')
    gain=Q(0)
    for i in range(1,len(weights)):
        a=Q(weights[i],10**6)
        w=1-R*a*a
        h=((1-a*a)/w-w)/2
        k=(w+(1+a*a)/w)/2-1
        assert min(h,k)>=0
        if a<0:
            from strip_family import strip
            _,upper=strip(list(map(int,paths[i-1])))
            gain+=6*(a/w*upper+(h*U[i]-k*M[i])/10**9)
        else:
            assert min(h,k,a)>=0
            gain+=6*(a/w*L[i]+h*U[i]-k*M[i])/10**9
    extra=Q(0)
    for p,mass,G2 in out:
        tx,ty,txy=tensor(weights,p)
        a,b,c=one-tx,one-ty,-txy
        for j in range(3):
            x,y,t=tensor(weights,tuple(p[l] if j==l else 0 for l in range(3)))
            a+=x-one
            b+=y-one
            c+=t
        extra+=((a+b)*mass+((a-b)-ii*c*2)*G2).lo()/2
    print(weights,float(gain),float(extra),float(gain+extra),float(AG/(1+gain+extra)),flush=True)
    return gain+extra

if __name__=='__main__':
    assert __debug__

AMPLITUDES=[0,5568,8011,6066,1213,3316,2930,0]
def signed_inputs(weights):
    from strip_simpson import integral
    from strip_tensor import strip
    for i,p in enumerate(paths,1):
        if not weights[i]:continue
        l,u=strip(list(map(int,p)))
        assert l>Q(L[i],10**9) and u>Q(U[i],10**9)
        assert integral(p)[1]<Q(M[i],10**9)
if __name__=='__main__':
    signed_inputs(AMPLITUDES)
    gain=direct(AMPLITUDES)
    assert gain>Q('.00000999140777') and AG/(1+gain)<Q('.471856938938')
