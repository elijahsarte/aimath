"""Three radial tiers for the conditional deformation energy."""
from triangle import S,Q,AG,geometry,angular,factorial
from three_shear15 import SS,I,tr,mm,det
from itertools import product


def matrix(signs):
    return [[sum(s*A[i][j] for s,A in zip(signs,SS)) for j in range(2)] for i in range(2)]


def rank(signs):
    M=matrix(signs)
    count=sum(x!=0 for x in signs)
    assert (det(M).sign()==0)==(count<=1)


def remainder(signs,t,k):
    M=matrix(signs)
    A=[[I[i][j]+M[i][j]*t for j in range(2)] for i in range(2)]
    D=det(A)
    assert D.sign()>0
    C=[[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
    P=mm(C,tr(C))
    V=[[I[i][j]*k*t*t-(P[i][j]/D-I[i][j]+t*(M[i][j]+M[j][i])) for j in range(2)] for i in range(2)]
    assert S(0)<=V[0][0] and S(0)<=V[1][1] and S(0)<=det(V)


def reflect(line,i):
    # h0(1+|z|²)-2C(sum h_j n_j)·z, n_j separated by 120 degrees
    k=S(Q(5,2),Q(3,2))
    p,h=line
    x=(3*h[i]-sum(h))/2
    w=[(k-1)*a for a in h]
    w[i]+=2*p-2*k*x
    return (k+1)*p-2*k*x,w


def radius(codes,r):
    k=S(Q(5,2),Q(3,2))
    for seq in product(range(3),repeat=codes):
        if any(a==b for a,b in zip(seq,seq[1:])):
            continue
        line=S(1),[S(int(i==seq[-1])) for i in range(3)]
        for i in reversed(seq[:-1]):
            line=reflect(line,i)
        p,h=line
        norm=k*(3*sum(a*a for a in h)-sum(h)**2)/2
        assert p.sign()>0 and 0<r<1
        assert 4*r*r*norm <= (1+r*r)**2*p*p


if __name__=="__main__":
    radius(2,Q(1,2))
    radius(3,Q(59,100))
    t=Q(292,10**6)
    k2=Q("1.5005")
    k3=Q("3.000001")
    shape=Q("1.125001")
    print(geometry(t,k3,shape))
    count=0
    signs=list(product(range(-1,2),repeat=3))
    for s in signs:
        rank(s)
        if sum(x!=0 for x in s)<=1:
            remainder(s,t,Q(1))
            for z in signs:
                rank(tuple(a-b for a,b in zip(s,z)))
                count+=1
        if sum(x!=0 for x in s)<=2:
            remainder(s,t,k2)
    assert count==189
    log2=Q(".693148")
    log3=Q(".527633")
    for r,L in ((Q(1,2),log2),(Q(59,100),log3)):
        assert sum(L**j/factorial(j) for j in range(10))>1/r
    B=angular(64)+(k2-1)*log2+(k3-k2)*log3
    gain=Q(".002022")*t-(B+shape)*t*t
    print(float(B),float(gain),float(AG/(1+gain)))
    assert B<Q("2.338913") and gain>Q("0.00000029507")
    assert AG/(1+gain)<Q(".471861514218")<Q(".47186155144")
