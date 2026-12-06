"""Independent integer/rational checks; not substitutes for Lean proofs.
R87--R92 third-row arithmetic tested an auxiliary six-weight inequality, not the actual
Goodman row. R93 tests actual weights from d(2,k,3) and polynomial coefficients.
"""
from fractions import Fraction as Q
from math import factorial as F, comb, prod


def d(p, k, n):
    assert 1 <= k <= p < n
    return Q(2*k*F(n+p), F(p+k)*F(p-k)*F(n-p-1)*(n*n-k*k))


def extended(p, k, n):
    # Grinshpan boundary conventions, for n >= p+1.
    if k == 0:
        return Q(0)
    if k == p+1:
        return Q(n == p+1)
    if k == p+2:
        return Q(-1 if n == p+2 else 0)
    return d(p,k,n)


def row(p,k,n):
    return Q(n,k)*prod(Q(n*n-j*j,k*k-j*j) for j in range(1,p+1) if j!=k)


def det(a):
    a = [list(map(Q,r)) for r in a]
    out = Q(1)
    for i in range(len(a)):
        pivot = next((j for j in range(i,len(a)) if a[j][i]),None)
        if pivot is None: return Q(0)
        if pivot != i:
            a[i],a[pivot]=a[pivot],a[i];out=-out
        v=a[i][i];out*=v
        for j in range(i+1,len(a)):
            m=a[j][i]/v
            for k in range(i+1,len(a)): a[j][k]-=m*a[i][k]
    return out


def power_coeff(m,n):
    return comb(n+m-1,2*m-1) if n>=m else 0


def run():
    count=0
    for p in range(1,11):
        for k in range(1,p+1):
            for n in range(p+1,p+21):
                target=d(p,k,n)
                assert row(p,k,n)==(-1)**(p-k)*target
                count+=1
                if p>=2:
                    assert target==sum((n-j)*(extended(p-1,k-1,j)+2*extended(p-1,k,j)+extended(p-1,k+1,j)) for j in range(p,n))
                    count+=1
                if p<=6:
                    matrix=[[power_coeff(m,r) for m in range(k,p+1)] for r in [n,*range(k+1,p+1)]]
                    assert det(matrix)==(-1)**(p-k)*target
                    count+=1
                assert target>0
    assert d(2,1,3)==5 and d(2,2,3)==4
    assert [d(4,k,5) for k in range(1,5)]==[42,48,27,8]
    # Coefficientwise Bieberbach bounds alone cannot control the determinant.
    c2,c3=Q(2),Q(-3)
    assert abs(c2)<=2 and abs(c3)<=3 and abs(c3-2*c2*c2)>5
    print(f'PASS: {count} exact product, determinant, recurrence comparisons; boundary and obstruction checks')
    # Exact rational samples for the generalized dominance lemma on real points.
    # This checks the algebraic certificate, not the existence of regular fibers.
    fiber_count = 0
    for p in range(1, 13):
        for t in range(-5, 6):
            a = [Q((j+1)*t, p+2) for j in range(p+1)]
            lower = sum(map(abs, a))
            for delta in [Q(1, 7), Q(1), Q(7, 3)]:
                leading = lower + delta
                for z in [Q(-3), Q(-1), Q(1), Q(4, 3), Q(3)]:
                    value = sum(a[j]*z**j for j in range(p+1)) + leading*z**(p+1)
                    assert abs(value) >= delta
                    fiber_count += 1
    print(f'PASS: {fiber_count} exact rational regular-fiber exclusion samples')
    # Koebe cross multiplication identity and nonzero denominators on rational disk points.
    koebe_count = 0
    for i in range(-9, 10):
        x = Q(i, 10)
        for j in range(-9, 10):
            y = Q(j, 10)
            assert x*(1-y)**2-y*(1-x)**2 == (x-y)*(1-x*y)
            assert (x/(1-x)**2 == y/(1-y)**2) == (x == y)
            koebe_count += 1
    print(f'PASS: {koebe_count} exact Koebe identity and injectivity samples')

def revision3_checks():
    # Construct a nonzero small value avoiding a finite set, including zero.
    # The radius construction is the same as the Lean induction, with rationals.
    cases = 0
    for p in range(1, 13):
        for radius in [Q(1, 100), Q(1, 3), Q(2), Q(17, 2)]:
            for offset in range(-3, 4):
                forbidden = {Q(j+offset, p+1) for j in range(-p, p+1)} | {Q(0)}
                cap = min([radius] + [abs(v) for v in forbidden if v])
                w = cap/2
                assert 0 < abs(w) < radius and w not in forbidden
                cases += 1
    print(f'PASS: {cases} exact finite critical-value avoidance samples')
    # Repeated-zero example: F(z)=(z-r)^m; F(r)=Fprime(r)=0.
    # At w=t^m, the explicit real root r+t is regular. This is not an FTA proof.
    cases = 0
    for m in range(2, 11):
        for r in [Q(-1, 3), Q(0), Q(1, 4)]:
            for t in [Q(1, 100), Q(1, 10), Q(1, 3)]:
                z, w = r+t, t**m
                assert (z-r)**m == w and m*(z-r)**(m-1) != 0
                cases += 1
    print(f'PASS: {cases} repeated-root perturbation samples')
    # Conditional composition bounds; real coefficient samples, not univalence claims.
    cases = 0
    for i in range(-8, 9):
        c2 = Q(i, 4)
        for j in range(-4, 5):
            c3 = c2*c2+Q(j, 4)
            for c4 in [Q(-4), Q(0), Q(4)]:
                assert abs(c4-5*c2*c3+5*c2**3) <= 14
                assert abs(2*c3-5*c2*c2) <= 14
                assert abs(3*c2) <= 6
                cases += 3
    print(f'PASS: {cases} conditional cubic transfer-row inequalities')


def revision5_checks():
    radial, violation, jet = 0, 0, 0
    for p in range(1, 9):
        for n in range(p+1, p+7):
            b = [Q(0)] + [Q((-1)**j*(j+1), 3) for j in range(1,n+1)]
            B = sum(d(p,k,n)*abs(b[k]) for k in range(1,p+1))
            for r in [Q(1,4), Q(1,2), Q(3,4), Q(99,100)]:
                for z in [Q(-3,4), Q(0), Q(2,3)]:
                    assert sum(b[j]*(r*z)**j for j in range(n+1)) == sum(b[j]*r**j*z**j for j in range(n+1))
                    assert abs(r*z) < 1
                    radial += 1
                # Build a deliberately violating coefficient vector (not an admissible function).
                # Its violation must persist at some radius strictly below one.
                bad = b.copy(); bad[n] = B + 1
                for m in range(1, 50):
                    t = 1-Q(1,2**m)
                    if abs(bad[n])*t**n > sum(d(p,k,n)*abs(bad[k])*t**k for k in range(1,p+1)):
                        break
                else:
                    raise AssertionError('strict violation did not persist')
                violation += 1
                c = b + [Q(7), Q(-11), Q(9)]
                assert c[n] == b[n] and sum(d(p,k,n)*abs(c[k]) for k in range(1,p+1)) == B
                jet += 1
    print(f'PASS: {radial} exact radial substitutions; {violation} persistent strict violations; {jet} finite-jet invariance checks')

def revision6_checks():
    # Uniform radial majorant: all rational points here lie in |z| <= S.
    majorants = 0
    for r in [Q(1, 5), Q(1, 2), Q(3, 4), Q(19, 20)]:
        S = (1+1/r)/2
        assert 1 < S and r*S < 1
        for j in range(0, 13):
            for b in [Q(-7, 3), Q(0), Q(5, 2)]:
                for z in [-S, -S/2, Q(0), S/3, S]:
                    assert abs(b*r**j*z**j) <= abs(b*(r*S)**j)
                    majorants += 1
    # Exact finite Taylor representation and equality of the required jet.
    truncations = 0
    for n in range(2, 15):
        for N in [n+1, n+2, n+7]:
            for r in [Q(1, 4), Q(3, 5), Q(99, 100)]:
                b = lambda j: Q(0) if j == 0 else Q((-1)**j*(j+1), 7)
                c = lambda j: b(j)*r**j
                t = lambda j: c(j) if j < N else Q(0)
                assert all(t(j)==c(j) for j in range(n+1))
                assert all(t(j)==0 for j in range(N,N+5))
                for z in [Q(-3, 4), Q(0), Q(4, 5)]:
                    assert sum(t(j)*z**j for j in range(N+5)) == sum(b(j)*(r*z)**j for j in range(N))
                    truncations += 1
    print(f'PASS: {majorants} exact radial uniform-majorant samples; {truncations} finite Taylor representation checks')

def revision7_checks():
    # Exact rational root-factor bounds for collapsing root families.
    # This tests finite algebra only, not the maximum modulus principle or
    # the analytic multiplicity-to-valence theorem.
    sep = dom = collisions = 0
    for m in range(1, 9):
        for t in [Q(5,4), Q(3,2), Q(2), Q(3)]:
            for N in [2, 5, 13]:
                roots = [Q(j, m*N) for j in range(m)]
                assert len(set(roots)) == m
                for z in [-t, t]:
                    assert prod(abs(z-a) for a in roots) >= (t-1)**m
                    sep += 1
                # P(z)-w = product(z-a)*Q(z), Q(z)=1+z².
                # Uniform circle bound for complex z: (t+1)^m (1+t²).
                M = (t+1)**m * (1+t*t)
                C = M/(t-1)**m
                for z in [-t/2, Q(-1,3), Q(0), Q(1,3), t/2]:
                    factor = prod(z-a for a in roots)
                    assert abs(factor*(1+z*z)) <= C*abs(factor)
                    dom += 1
                    # The limiting polynomial has a root of multiplicity m.
                    assert abs(z**m*(1+z*z)) <= C*abs(z)**m
                    collisions += 1
    print(f'PASS: {sep} exact boundary factor checks; {dom} quotient domination checks; {collisions} limiting collision checks')

def revision8_checks():
    # Exact finite cluster partition and product inequalities; these do not test
    # the analytic inverse function theorem or certify the limiting argument.
    from itertools import product
    partitions = estimates = models = 0
    for m in range(1, 6):
        for centers in product([Q(-1), Q(0), Q(1)], repeat=m):
            clusters = {a: [i for i in range(m) if centers[i] == a] for a in set(centers)}
            assert sorted(i for inds in clusters.values() for i in inds) == list(range(m))
            partitions += 1
            for z in [Q(-3,2), Q(-1,2), Q(0), Q(1,2), Q(3,2)]:
                full = prod(abs(z-a) for a in centers)
                for a, inds in clusters.items():
                    q = len(inds)
                    assert full <= abs(z-a)**q * Q(3)**(m-q)
                estimates += 1
    for q in range(1, 9):
        for a in [Q(-1,2), Q(0), Q(1,2)]:
            for A in [Q(-2), Q(1), Q(3)]:
                for d in [Q(-1,4), Q(0), Q(1,4)]:
                    z = a+d
                    h = (z-a)*(1+z-a)
                    assert (z-a)**q * A*(1+z-a)**q == A*h**q
                    models += 1
    print(f'PASS: {partitions} exact cluster partitions; {estimates} cluster product cases; {models} local power-coordinate model checks')


def revision9_checks():
    # Exact finite arithmetic, not certification of analytic valence or density.
    from itertools import combinations
    counts = factors = products = 0
    for d in range(1, 8):
        for interior in range(d+1):
            for p in range(interior, d+1):
                assert d-interior >= d-p
                counts += 1
    # Real rational exterior roots are a subset of complex exterior roots.
    pool = [Q(-3), Q(-2), Q(-1), Q(1), Q(3,2), Q(2)]
    for z in [Q(-1), Q(-3,4), Q(-1,2), Q(0), Q(1,3), Q(3,4), Q(1)]:
        for a in pool:
            assert 1-abs(z) <= abs(1-z/a) <= 1+abs(z)
            factors += 1
        for k in range(len(pool)+1):
            for roots in combinations(pool, k):
                value = prod(abs(1-z/a) for a in roots)
                assert (1-abs(z))**k <= value <= (1+abs(z))**k
                products += 1
    print(f'PASS: {counts} exterior cardinality checks; {factors} normalized factor checks; {products} exterior product checks')

def revision10_checks():
    # Exact polynomial remainders modulo X^m-u: if B(u)=0, every
    # m-th root shares A(u). No numerical root finder or valence inference.
    cases = 0
    for m in range(2, 13):
        for k in range(1, m):
            for b in [Q(-2), Q(-1,3), Q(1,2), Q(2)]:
                for c in [Q(-5), Q(-3), Q(3), Q(5)]:
                    u = -b/c
                    assert 0 < abs(u) < 1
                    assert b+c*u == 0
                    for A in [[Q(0), Q(1)], [Q(1), Q(-2), Q(3)], [Q(-1), Q(0), Q(2), Q(4)]]:
                        coeff = {m*j: a for j,a in enumerate(A)}
                        coeff[k] = b
                        coeff[m+k] = c
                        remainder = [Q(0)]*m
                        for j,a in coeff.items():
                            remainder[j % m] += a*u**(j//m)
                        assert remainder[0] == sum(a*u**j for j,a in enumerate(A))
                        assert all(v == 0 for v in remainder[1:])
                        cases += 1
    print(f'PASS: {cases} exact rotational common-fiber obstruction checks')

def revision11_checks():
    # Exact Gaussian-rational arithmetic: root moduli and coefficients
    # are compared by squared norms, avoiding floating-point square roots.
    from itertools import combinations_with_replacement
    def add(x,y): return (x[0]+y[0],x[1]+y[1])
    def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def nsq(x): return x[0]**2+x[1]**2
    pool=[(Q(-1),Q(0)),(Q(1),Q(0)),(Q(0),Q(1)),(Q(0),Q(-1)),
          (Q(3,5),Q(4,5)),(Q(-3,2),Q(1,2)),(Q(2),Q(0))]
    cases=0
    for d in range(7):
        for roots in combinations_with_replacement(pool,d):
            coeff=[(Q(1),Q(0))]
            for a in roots:
                assert nsq(a)>=1
                new=[(Q(0),Q(0))]*(len(coeff)+1)
                for j,c in enumerate(coeff):
                    new[j]=add(new[j],mul(c,(-a[0],-a[1])))
                    new[j+1]=add(new[j+1],c)
                coeff=new
            for j,c in enumerate(coeff):
                assert nsq(c)<=comb(d,j)**2*nsq(coeff[0])
                cases+=1
    # Equality for repeated unit roots; this is sharp for the root constraint,
    # not asserted sharp for all p-valent two-residue functions.
    for d in range(1,13):
        for j in range(d+1):
            assert abs((-1)**(d-j)*comb(d,j))==comb(d,j)
            cases+=1
    print(f'PASS: {cases} exact exterior-root binomial coefficient checks (including repeated and complex roots)')

def revision12_checks():
    # Finite-degree envelope for factorized polynomials; repeated roots,
    # cancellation, zero coefficients and boundary exterior roots included.
    from itertools import combinations_with_replacement, product
    def mul_factor(poly, a):
        new = [Q(0)]*(len(poly)+1)
        for j,c in enumerate(poly):
            new[j] -= a*c
            new[j+1] += c
        return new
    divcases = envcases = 0
    pool = [Q(-3), Q(-1), Q(1), Q(3,2)]
    for p in range(1,4):
        for low in product([Q(-1),Q(0),Q(1)], repeat=p+1):
            for r in range(4):
                for roots in combinations_with_replacement(pool,r):
                    P=list(low)
                    for a in roots:
                        R=P; P=mul_factor(R,a)
                        M=max(abs(x) for x in P[:p+1])
                        for j in range(p+1):
                            assert abs(R[j])*abs(a)<=(j+1)*M
                            divcases+=1
                    M=max(abs(x) for x in P[:p+1])
                    for c in P:
                        assert abs(c)<=(2*(p+1))**r*M
                        envcases+=1
    print(f'PASS: {divcases} exact exterior division checks; {envcases} finite-degree envelope checks')

def revision13_checks():
    # Geometric weighted norms; test actual factor convolution, not assumed valence.
    from itertools import combinations_with_replacement, product
    divcases = envcases = 0
    for p in range(1,4):
        for low in product([Q(-1),Q(0),Q(1)], repeat=p+1):
            for count in range(4):
                for roots in combinations_with_replacement([Q(-2),Q(-1),Q(1),Q(3,2)],count):
                    for r in [Q(1,5),Q(1,2),Q(4,5)]:
                        P=list(low)
                        for a in roots:
                            R=P; P=[Q(0)]*(len(R)+1)
                            for j,c in enumerate(R):
                                P[j]-=a*c; P[j+1]+=c
                            M=max(abs(c)*r**j for j,c in enumerate(P[:p+1]))
                            for j in range(p+1):
                                assert abs(R[j])*r**j*abs(a)*(1-r)<=M
                                divcases+=1
                            L=max(abs(c)*r**j for j,c in enumerate(R))
                            for j,c in enumerate(P):
                                assert abs(c)*r**j <= (1+r)*L*abs(a)
                        M=max(abs(c)*r**j for j,c in enumerate(P[:p+1]))
                        for j,c in enumerate(P):
                            assert abs(c)*r**j <= ((1+r)/(1-r))**count*M
                            envcases+=1
    for count in range(1,101):
        r=Q(1,2*count+1)
        assert ((1+r)/(1-r))**count == (1+Q(1,count))**count < 3
    print(f'PASS: {divcases} weighted exterior division checks; {envcases} weighted envelope checks; 100 radius optimization checks')

def revision14_checks():
    # Full coefficient jet: exact rational exterior-factor convolutions and
    # independent closed form of the recursive majorant.
    from itertools import combinations_with_replacement, product
    def envelope(p,s,b,n):
        if s==0:
            return b[n] if n<=p else Q(0)
        pref=[sum(b[:j+1]) for j in range(p+1)]
        return envelope(p,s-1,pref,n)+(envelope(p,s-1,pref,n-1) if n else 0)
    def formula(p,s,b,n):
        if s==0: return b[n] if n<=p else Q(0)
        return sum(b[j]*comb(s+l-j-1,l-j)*comb(s,n-l)
                   for j in range(p+1) for l in range(j,p+1) if 0<=n-l<=s)
    cases=0; identities=0
    for p in range(1,4):
        for low in product([Q(-1),Q(0),Q(1)],repeat=p+1):
            for s in range(4):
                for roots in combinations_with_replacement([Q(-2),Q(-1),Q(1),Q(3,2)],s):
                    P=list(low)
                    for a in roots:
                        R=P; P=[Q(0)]*(len(R)+1)
                        for j,c in enumerate(R):
                            P[j]-=a*c; P[j+1]+=c
                    b=list(map(abs,P[:p+1]))
                    for n in range(len(P)+1):
                        v=envelope(p,s,b,n)
                        assert (abs(P[n]) if n<len(P) else 0)<=v
                        assert v==formula(p,s,b,n)
                        cases+=1
    for s in range(1,16):
        for p in range(1,5):
            for n in range(p+s+2):
                b=[Q(j) for j in range(p+1)]
                # Independent iteration without the recursive evaluator.
                x=b[:]
                for _ in range(s): x=[sum(x[:j+1]) for j in range(p+1)]
                for _ in range(s): x=[(x[j] if j<len(x) else 0)+(x[j-1] if j else 0) for j in range(len(x)+1)]
                assert (x[n] if n<len(x) else 0)==formula(p,s,b,n)
                identities+=1
    assert formula(2,13,[Q(0),Q(1),Q(1)],3)==260
    for s in range(3,33):
        coeff=[0]+[(-1)**j*comb(s,j) for j in range(s+1)]
        assert coeff[1]==1 and abs(coeff[2])==s>2
    print(f'PASS: {cases} coefficientwise exterior envelope checks; {identities} closed-form identities; 30 zero-fiber obstruction checks')

def revision15_checks():
    # Construct exact rational polynomials with two distinct exterior roots.
    # Test the divided-difference identities independently of the majorants.
    from itertools import combinations, product
    cases=0; identities=0; criterion=0
    def horner(b,n,x):
        v=b[0]
        for j in range(1,n+1): v=x*v+b[j]
        return v
    def diff(b,n,x,y):
        v=Q(0)
        for j in range(n): v=x*v+horner(b,j,y)
        return v
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for p in range(1,6):
        for low in product([Q(-1),Q(0),Q(1)],repeat=p+1):
            for a,c in combinations([Q(-3),Q(-2),Q(-1),Q(1),Q(3,2),Q(3)],2):
                b=mul(mul(list(low),[-a,Q(1)]),[-c,Q(1)])
                x,y=1/a,1/c
                d0=diff(b,p+1,x,y)
                assert horner(b,p+2,x)==horner(b,p+2,y)==0
                assert b[p+1]==-(x*d0+y*horner(b,p,y))
                assert b[p+2]==x*y*d0
                for n in range(p+3):
                    assert horner(b,n,x)-horner(b,n,y)==(x-y)*diff(b,n,x,y)
                    assert horner(b,n,x)*a**n==sum(b[j]*a**j for j in range(n+1))
                    identities+=2
                M=sum(abs(b[j]) for j in range(p+1))
                W=sum((p+1-j)*abs(b[j]) for j in range(p+1))
                assert abs(b[p+1])<=W+M
                assert abs(b[p+2])<=W
                cases+=2
    # Construct positive examples of forbidden fibers and verify exact equality.
    for p in range(1,6):
        for nodes in combinations([Q(-3,4),Q(-1,2),Q(-1,4),Q(0),Q(1,4),Q(1,2),Q(3,4)],p+1):
            for w in [Q(-2),Q(0),Q(3,2)]:
                b=[Q(1),Q(2)]
                for a in nodes: b=mul(b,[-a,Q(1)])
                b[0]+=w
                assert all(sum(c*a**j for j,c in enumerate(b))==w for a in nodes)
                criterion+=1
    assert d(2,1,3)==5 and d(2,2,3)==4 and d(2,1,4)==16 and d(2,2,4)==10
    print(f'PASS: {cases} joint exterior-root bounds; {identities} exact Horner identities; {criterion} forbidden-fiber constructions; 4 Goodman constants')

def revision16_checks():
    from itertools import combinations, product
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    def horner(b,n,x):
        v=b[0]
        for j in range(1,n+1): v=x*v+b[j]
        return v
    def diff(b,n,x,y):
        v=Q(0)
        for j in range(n): v=x*v+horner(b,j,y)
        return v
    def second(b,n,x,y,z):
        v=Q(0)
        for j in range(n): v=x*v+diff(b,j,y,z)
        return v
    bounds=identities=0
    for p in range(1,5):
        for low in product([Q(-1),Q(0),Q(1)],repeat=p+1):
            for roots in combinations([Q(-3),Q(-2),Q(-1),Q(1),Q(3,2),Q(3)],3):
                b=list(low)
                for a in roots: b=mul(b,[-a,Q(1)])
                x,y,z=(1/a for a in roots)
                K=second(b,p+1,x,y,z); J=diff(b,p+1,y,z); H=horner(b,p,z)
                assert b[p+1]==-(x*x*K+(x+y)*J+z*H)
                assert b[p+2]==x*x*(y+z)*K+(x*y+x*z+y*z)*J
                assert b[p+3]==-x*y*z*(x*K+J)
                identities+=3
                for n in range(p+4):
                    assert diff(b,n,x,y)-diff(b,n,x,z)==(y-z)*second(b,n,x,y,z)
                    identities+=1
                M=sum(abs(b[j]) for j in range(p+1))
                W=sum((p+1-j)*abs(b[j]) for j in range(p+1))
                V=sum(comb(p+1-j,2)*abs(b[j]) for j in range(p+1))
                assert abs(b[p+1])<=V+2*W+M
                assert abs(b[p+2])<=2*V+3*W
                assert abs(b[p+3])<=V+W
                bounds+=3
    assert d(2,1,5)==35 and d(2,2,5)==20
    print(f'PASS: {bounds} three-root coefficient bounds; {identities} exact second divided-difference and elimination identities; 2 Goodman constants')

def revision17_checks():
    from itertools import combinations_with_replacement, product
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    def ev(a,x):
        return sum(c*x**j for j,c in enumerate(a))
    def derivative(a):
        return [j*a[j] for j in range(1,len(a))]
    repeated=scaled=dominant=balanced=0
    nodes=[Q(-3,4),Q(-1,2),Q(0),Q(1,4),Q(3,4)]
    for m in range(2,7):
        for a in combinations_with_replacement(nodes,m):
            for w in [Q(-1),Q(0),Q(2)]:
                q=[Q(2),Q(-1),Q(3)]
                f=q[:]
                for x in a: f=mul(f,[-x,Q(1)])
                f[0]+=w
                for x in set(a):
                    g=f[:];g[0]-=w
                    for _ in range(a.count(x)):
                        assert ev(g,x)==0
                        g=derivative(g)
                        repeated+=1
                delta=min(1-abs(x) for x in a); r=1-delta/2
                c=[x/r for x in a]
                assert all(abs(x)<=1 for x in c)
                for z in [Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]:
                    assert ev(f,r*z)-w == r**m*prod(z-x for x in c)*ev(q,r*z)
                    assert abs(ev(f,r*z)-w)<=prod(abs(z-x) for x in c)*abs(ev(q,r*z))
                    scaled+=1
    for p in range(1,5):
        for n in range(p+1,p+6):
            for low in product([Q(-1),Q(0),Q(1)],repeat=p):
                mass=sum(map(abs,low)); lead=mass+1
                for z in [Q(-3),Q(-2),Q(-1),Q(1),Q(2),Q(3)]:
                    val=sum(a*z**(j+1) for j,a in enumerate(low))+lead*z**n
                    assert abs(val)>= (lead-mass)*abs(z)**n
                    dominant+=1
    for a in range(51):
        for b in range(a,51):
            assert 6*a+3*b<=5*a+4*b
            balanced+=1
    print(f'PASS: {repeated} repeated-root derivative identities; {scaled} scaled factor identities/majorants; {dominant} sparse leading dominance checks; {balanced} balanced quintic comparisons')

def revision18_checks():
    from itertools import product, combinations_with_replacement
    centered=saturated=odd=critical=0
    vals=[Q(-1),Q(0),Q(1)]
    def ev(a,z): return sum(x*z**j for j,x in enumerate(a))
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for a in product(vals,repeat=6):
        if not a[5]: continue
        for c in [Q(-1,2),Q(0),Q(1,2)]:
            for r in [Q(1,4),Q(1,2)]:
                b=[Q(0)]+[sum(comb(j,k)*a[j]*c**(j-k) for j in range(k,6))*r**k for k in range(1,6)]
                for z in [Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]:
                    assert ev(b,z)==ev(a,c+r*z)-ev(a,c)
                    centered+=1
                if b[1]==0:
                    # Only check exact factorization, not the valence inequality for arbitrary polynomials.
                    assert b[:2]==[0,0] and ev(b,Q(1))==ev(b[2:],Q(1))
                    critical+=1
    for d0 in range(1,7):
        for roots in combinations_with_replacement([Q(-3),Q(-1),Q(1),Q(2)],d0):
            q=[Q(2)]
            for a in roots: q=mul(q,[-a,Q(1)])
            for p0 in range(1,5):
                f=[Q(0)]*p0+q
                for j in range(d0+1):
                    assert abs(f[p0+j])<=comb(d0,j)*abs(f[p0])
                    saturated+=1
    for x,y in product([Q(-4),Q(-2),Q(-1),Q(1),Q(2),Q(4)],repeat=2):
        B=mul([-x,Q(1)],[-y,Q(1)])
        assert abs(B[1])<=2*abs(B[0]) and abs(B[2])<=abs(B[0])
        for z in [Q(-2),Q(-1),Q(0),Q(1),Q(2)]:
            f=[Q(0),B[0],Q(0),B[1],Q(0),B[2]]
            assert ev(f,z)==z*ev(B,z*z) and ev(f,-z)==-ev(f,z)
            odd+=1
    print(f'PASS: {centered} centered quintic identities; {critical} critical factorizations; {saturated} saturated fiber coefficient checks; {odd} odd quintic identities')

def revision19_checks():
    from itertools import product, combinations_with_replacement
    quadratic=pair=boundcases=tuplecases=0
    vals=[Q(-6),Q(-3),Q(-1),Q(-1,3),Q(0),Q(1,3),Q(1),Q(3),Q(6)]
    def ev(a,z): return sum(x*z**j for j,x in enumerate(a))
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for a,x,y in product(vals,repeat=3):
        if not a: continue
        b=-(x+y); c=x*y/a
        if abs(b)>3*abs(a)+abs(c)/3:
            v=max([x,y],key=abs)
            assert abs(v)>3*abs(a)
            t=a/v
            assert abs(t)<Q(1,3) and a+b*t+c*t*t==0
            quadratic+=1
    # Opposite fibers from exact factorized polynomials; no assertion
    # of global bivalence on these samples. Impose the separately certified
    # three-root fifth-coefficient estimate when testing the final bound.
    exterior=[Q(-3),Q(-1),Q(1),Q(2),Q(5)]
    for roots in combinations_with_replacement(exterior,3):
        q=[Q(1)]
        for r in roots: q=mul(q,[-r,Q(1)])
        for s in [Q(-3,4),Q(-1,2),Q(-1,4),Q(0),Q(1,4),Q(1,2),Q(3,4)]:
            t=s*s; a=mul([-t,0,1],q); a[0]+=t*q[0]
            assert a[0]==0 and a[1]+a[3]*t+a[5]*t*t==0
            assert q[0]==a[2]+t*a[4] and q[1]==a[3]+t*a[5]
            assert ev(a,s)==ev(a,-s)==t*q[0]
            for z in vals:
                assert ev(a,z)-t*q[0]==(z-s)*(z+s)*ev(q,z)
                pair+=1
            assert abs(q[1])<=3*abs(q[0]) and abs(q[2])<=3*abs(q[0]) and abs(q[3])<=abs(q[0])
            if abs(t)<=Q(1,3) and abs(a[5])<=3*abs(a[1])+abs(a[2]):
                assert abs(q[1])<=3*(abs(a[1])+abs(a[2]))
                assert abs(a[3])<=4*abs(a[1])+Q(10,3)*abs(a[2])
                boundcases+=1
    # Arbitrary saturated tuples including coincident interior nodes.
    for p in range(1,5):
        for nodes in combinations_with_replacement([Q(-1,2),Q(0),Q(1,2)],p):
            f=[Q(1)]
            for r in nodes: f=mul(f,[-r,Q(1)])
            for roots in combinations_with_replacement(exterior,2):
                q=[Q(1)]
                for r in roots: q=mul(q,[-r,Q(1)])
                g=mul(f,q)
                for z in vals:
                    assert ev(g,z)==prod(z-r for r in nodes)*ev(q,z)
                    tuplecases+=1
    print(f'PASS: {quadratic} quadratic small-root certificates; {pair} opposite-pair identities; {boundcases} conditional third-coefficient bounds; {tuplecases} saturated tuple identities')

def revision20_checks():
    from itertools import product, combinations_with_replacement
    from functools import lru_cache
    loc=identities=jetcases=sexticcases=orbits=weights=0
    vals=[Q(-12),Q(-6),Q(-3),Q(-1),Q(-1,3),Q(0),Q(1,3),Q(1),Q(3),Q(6),Q(12)]
    for a,x,y in product(vals,repeat=3):
        if not a: continue
        b=-(x+y); c=x*y/a
        if abs(b)>6*abs(a)+abs(c)/6:
            v=max([x,y],key=abs)
            assert abs(v)>6*abs(a)
            t=a/v
            assert abs(t)<Q(1,6) and a+b*t+c*t*t==0
            loc+=1
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    def ev(a,z): return sum(x*z**j for j,x in enumerate(a))
    for deg in range(1,8):
        for roots in combinations_with_replacement([Q(-3),Q(-1),Q(1),Q(2),Q(5)],deg):
            q=[Q(1)]
            for r in roots: q=mul(q,[-r,Q(1)])
            for s in [Q(-3,4),Q(-1,3),Q(-1,5),Q(0),Q(1,5),Q(1,3),Q(3,4)]:
                t=s*s; a=mul([-t,0,1],q); w=t*q[0]; a[0]+=w
                get=lambda j: q[j] if j<len(q) else Q(0)
                assert a[1]==-t*get(1) and a[0]==0
                for j in range(deg+1):
                    assert a[j+2]==get(j)-t*get(j+2)
                    identities+=1
                assert ev(a,s)==ev(a,-s)==w
                C2=comb(deg,2)
                if C2*abs(t)<=1:
                    for j in range(deg+1):
                        assert (1-C2*abs(t))*abs(get(j))<=comb(deg,j)*abs(a[2])
                        jetcases+=1
                    assert abs(get(1))<=C2*abs(a[1])+deg*abs(a[2])
                    if deg==4 and abs(t)<=Q(1,6):
                        assert abs(a[3])<=6*abs(a[1])+4*abs(a[2])+abs(a[5])/6
                        sexticcases+=1
    # Compare the certified recursive envelope against the stated sextic rows.
    @lru_cache(None)
    def env(s,b,n):
        if not s: return b[n] if n<=2 else Q(0)
        pref=tuple(sum(b[:j+1]) for j in range(len(b)))
        return env(s-1,pref,n)+(env(s-1,pref,n-1) if n else 0)
    for a,b in product([Q(0),Q(1,3),Q(1),Q(2),Q(3),Q(5)],repeat=2):
        u=(Q(0),a,b)
        for n,v in [(4,28*a+6*b),(5,17*a+4*b),(6,4*a+b)]:
            assert env(4,u,n)==v
            if n>=5 or b>=3*a:
                assert v<=d(2,1,n)*a+d(2,2,n)*b
            weights+=1
    # Exact Gaussian rational orbits (powers 1,2,4): distinct nonzero
    # powered values have disjoint sets of all their preimages in the disk.
    def cmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def cpow(a,m):
        out=(Q(1),Q(0))
        for _ in range(m): out=cmul(out,a)
        return out
    for m in (1,2,4):
        units=[(Q(1),Q(0))] if m==1 else [(Q(1),Q(0)),(Q(-1),Q(0))] if m==2 else [(Q(1),Q(0)),(Q(-1),Q(0)),(Q(0),Q(1)),(Q(0),Q(-1))]
        for k in range(1,6):
            nodes=[(Q(i,8),Q(0)) for i in range(1,k+1)]
            preimages=[cmul(z,u) for z in nodes for u in units]
            assert len(set(preimages))==k*m
            assert all(x*x+y*y<1 for x,y in preimages)
            for i,z in enumerate(nodes):
                assert all(cpow(v,m)==cpow(z,m) for v in preimages[i*m:(i+1)*m])
                orbits+=m
    print(f'PASS: {loc} sixth-radius root certificates; {identities} general pair coefficient identities; {jetcases} small-pair quotient bounds; {sexticcases} conditional sextic third bounds; {weights} sextic envelope comparisons; {orbits} exact power-fiber nodes')

def revision21_checks():
    """Joint two-root block: test bounds against exact exterior products and
    compare the two majorant operators on individual unit jets."""
    from itertools import combinations, product
    from functools import lru_cache
    @lru_cache(None)
    def block(p,k,b,n):
        if not k:
            if n<=p: return b[n]
            M=sum(b)
            W=sum((p+1-j)*v for j,v in enumerate(b))
            return W+M if n==p+1 else W if n==p+2 else Q(0)
        pref=tuple(sum(b[:j+1]) for j in range(p+1))
        return block(p,k-1,pref,n)+(block(p,k-1,pref,n-1) if n else 0)
    @lru_cache(None)
    def old(p,k,b,n):
        if not k: return b[n] if n<=p else Q(0)
        pref=tuple(sum(b[:j+1]) for j in range(p+1))
        return old(p,k-1,pref,n)+(old(p,k-1,pref,n-1) if n else 0)
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    checks=cmp=rows=0
    roots=[Q(-1),Q(-2,3),Q(-1,3),Q(1,4),Q(1,2),Q(1)]
    for p in range(1,5):
        for k in range(5):
            for r in combinations(roots,k+2):
                E=[Q(1)]
                for x in r: E=mul(E,[Q(1),-x])
                for u,v in product((Q(-2),Q(0),Q(1)),repeat=2):
                    for constant in (Q(0),Q(1,3)):
                        A=mul(E,[constant]+[u if j%2 else v for j in range(1,p+1)])
                        b=tuple(abs(x) for x in A[:p+1])
                        for n,a in enumerate(A):
                            assert abs(a)<=block(p,k,b,n)
                            checks+=1
            for j in range(p+1):
                b=tuple(Q(i==j) for i in range(p+1))
                for n in range(p+k+4):
                    assert block(p,k,b,n)<=old(p,k+2,b,n)
                    cmp+=1
    for a,b in product([Q(0),Q(1,4),Q(1),Q(2),Q(3),Q(5)],repeat=2):
        u=(Q(0),a,b)
        assert block(2,2,u,4)==20*a+6*b
        assert block(2,2,u,5)==15*a+4*b
        if b>=a: assert block(2,2,u,4)<=d(2,1,4)*a+d(2,2,4)*b
        rows+=2+(b>=a)
    for n in range(3,7):
        assert comb(4,n-2)<=d(2,2,n)
        rows+=1
    print(f'PASS: {checks} paired-block exterior product bounds; {cmp} unit-jet envelope comparisons; {rows} sextic row comparisons')

def revision22_checks():
    from fractions import Fraction as Q
    from itertools import product
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    def ev(a,x):
        return sum(v*x**j for j,v in enumerate(a))
    identities=quartics=pairs=counts=0
    grid=[Q(-1),Q(-2,3),Q(-1,2),Q(-1,3),Q(1,4),Q(1,2),Q(2,3),Q(1)]
    for a,b,c in product(grid,repeat=3):
        den=a*b+a*c+b*c
        if not den: continue
        e=-a*b*c/den
        if not e or abs(e)>1: continue
        v=[Q(1)]
        for r in (a,b,c,e): v=mul(v,[Q(1),-r])
        assert v[3]==0 and v[4]!=0
        assert 3*abs(v[1])<=8*abs(v[0])
        assert abs(v[2])<=2*abs(v[0])
        quartics+=2
        R=v[::-1]
        derivative=[j*R[j] for j in range(1,len(R))]
        S=[4*v[0],3*v[1],2*v[2]]
        for x in grid:
            assert ev(v,1/x)*x**4==ev(R,x)
            assert ev(derivative,1/x)*x**3==ev(S,x)
            identities+=2
        for t in [Q(-3,4),Q(-1,2),Q(-1,4),Q(0),Q(1,5),Q(1,2),Q(3,4)]:
            P=mul([-t,Q(0),Q(1)],v)
            assert P[5]==0
            assert P[1]==-t*v[1] and P[3]==v[1]
            assert 3*abs(P[3])<=6*abs(P[1])+8*abs(P[2])
            assert abs(P[3])<=5*abs(P[1])+4*abs(P[2])
            pairs+=2
    # Finite power fiber cardinality and budget: zero has one root, while
    # nonzero labels may contribute up to m; test every occupancy vector.
    for m in range(1,6):
        for q in range(5):
            for occ in product(range(m+1),repeat=q):
                assert sum(occ)<=q*m
                counts+=1
                if occ: assert min(occ[0],1)+sum(occ[1:])<=q*m
        for p in range(25):
            q=p//m
            assert q*m<=p<(q+1)*m
            counts+=1
    print(f'PASS: {identities} reciprocal derivative identities; {quartics} sparse exterior quartic inequalities; {pairs} missing-fifth saturated-pair comparisons; {counts} power-valence budget comparisons')


def revision23_checks():
    from fractions import Fraction as Q
    from itertools import product
    grid = [Q(-1), Q(-1,2), Q(0), Q(1,2), Q(1)]
    radii = [Q(-3,4),Q(-1,2),Q(-5,12),Q(-1,4),Q(0),Q(1,4),Q(5,12),Q(1,2),Q(3,4)]
    ids=annular=sparse=weights=transfer=0
    for roots in product(grid,repeat=4):
        q=[Q(1)]
        for r in roots:
            q=[(q[j] if j<len(q) else 0)-r*(q[j-1] if j else 0) for j in range(len(q)+1)]
        for u in radii:
            a=[Q(0),-u*q[0]]+[q[j]-u*(q[j+1] if j<4 else 0) for j in range(5)]
            for x in (Q(-1),Q(1,2),Q(2)):
                assert sum(v*x**j for j,v in enumerate(a)) == x*(x-u)*sum(v*x**j for j,v in enumerate(q))
                ids+=1
            if abs(u)>=Q(1,2):
                assert abs(a[4])<=16*abs(a[1])
                annular+=1
            if a[3]==a[5]==0:
                assert abs(a[4])<=16*abs(a[1])+10*abs(a[2])
                sparse+=1
    for t in [Q(j,120) for j in range(120)]:
        for A,B in product([Q(0),Q(1,2),Q(1),Q(3)], repeat=2):
            if t<=Q(5,12):
                assert 6*B+37*t*A<=16*A+10*B
            else:
                assert (6/t+1)*A<=16*A+10*B
            sparse+=1
    for p in range(1,21):
        for n in range(p+1,p+41):
            assert d(p,p,n)>=Q(n,p)
            weights+=1
        for k in range(2,21):
            for a in [Q(0),Q(1,5),Q(1),Q(10)]:
                assert k*a<=d(p,p,p*k)*a
                transfer+=1
    print(f'PASS: {ids} zero-pair polynomial identities; {annular} annular-zero fourth bounds; {sparse} sparse sextic comparisons; {weights} diagonal weight bounds; {transfer} power coefficient transfers')

def revision24_checks():
    from itertools import product
    from random import Random
    rng=Random(24)
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    def ev(a,x): return sum(v*x**j for j,v in enumerate(a))
    grid=[Q(-1),Q(-3,4),Q(-1,2),Q(-1,4),Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)]
    polar=small=quartic=sextic=0
    # Arbitrary-degree exterior polynomials from exact reciprocal roots.
    for degree in range(1,13):
        for _ in range(100):
            q=[Q(1)]
            for j in range(degree): q=mul(q,[Q(1),rng.choice([x for x in grid if x])])
            R=q[::-1]
            derivative=[(j+1)*R[j+1] for j in range(degree)]
            S=derivative[::-1]
            e=max(j for j,x in enumerate(S) if x)
            for j in range(degree):
                assert S[j]==(degree-j)*q[j]
                assert abs(S[j])<=comb(e,j)*abs(S[0])
                polar+=2
            for x in (Q(-2),Q(-1,2),Q(1,3),Q(2)):
                assert ev(S,x)==ev(derivative,1/x)*x**(degree-1)
                polar+=1
    for a,b,c in product(grid,repeat=3):
        if abs(a*b*c)<=Q(1,8):
            assert min(map(abs,(a,b,c)))<=Q(1,2)
            assert abs(a*b+a*c+b*c)<=2
            small+=2
    for roots in product(grid,repeat=4):
        if 0 in roots: continue
        q=[Q(1)]
        for r in roots: q=mul(q,[Q(1),-r])
        if abs(q[3])<=Q(1,2)*abs(q[0]):
            assert abs(q[2])<=4*abs(q[0]);quartic+=1
        u=q[3]/q[4]
        if abs(u)>=1:continue
        a=mul([Q(0),-u,Q(1)],q)
        assert a[5]==0
        A,B,C=map(abs,a[1:4]);T=abs(u)
        # The third row is an explicit premise, certified for bivalent sextics.
        # Constructed polynomials are not assumed bivalent.
        if 3*C<=6*A+8*B:
            assert abs(a[4])<=16*A+10*B;sextic+=1
    for T,A0,B0 in product([Q(j,120) for j in range(120)], [Q(0),Q(1,3),Q(1),Q(5)], [Q(0),Q(1,3),Q(1),Q(5)]):
        A=T*A0;B=B0
        C=2*A+Q(8,3)*B
        if T<=Q(1,3):
            if A0<=B+T*C+4*T*A:
                assert 4*A0+T*A<=16*A+10*B;sextic+=1
        elif T<=Q(1,2):
            assert 4*A0+T*A<=16*A+10*B;sextic+=1
        else:
            assert 6*A0+T*A<=16*A+10*B;sextic+=1
    print(f'PASS: {polar} polar coefficient/evaluation and envelope checks; {small} small disk cubic checks; {quartic} exterior small-cubic quartic checks; {sextic} missing-fifth conditional fourth comparisons')

def revision25_checks():
    from itertools import product
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    grid=[Q(-1),Q(-3,4),Q(-1,2),Q(-1,4),Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)]
    cubic=quartic=pair=gap=0
    for a,b,c in product(grid,repeat=3):
        if abs(a*b*c)<=Q(1,8):
            assert abs(a+b+c)<=Q(5,2)
            assert abs(a*b+a*c+b*c)<=2
            cubic+=2
    for roots in product(grid,repeat=4):
        if 0 in roots: continue
        q=[Q(1)]
        for r in roots: q=mul(q,[Q(1),-r])
        if abs(q[3])<=abs(q[0])/2:
            assert 3*abs(q[1])<=10*abs(q[0])
            assert abs(q[2])<=4*abs(q[0])
            quartic+=2
        for t in [Q(-3,4),Q(-1,3),Q(-1,4),Q(-1,8),Q(0),Q(1,8),Q(1,4),Q(1,3),Q(3,4)]:
            a=mul([-t,Q(0),Q(1)],q)
            A,B,C,E=map(abs,(a[1],a[2],a[3],a[5]))
            # Constructed factors need not be bivalent; exterior quotient
            # roots ensure the premises of the algebraic pair argument.
            if E<=B/5:
                assert C<=4*A+Q(53,15)*B
                assert C<=5*A+4*B
                pair+=2
    # Products of 1-r*z^k with 0<|r|<=1 have only exterior roots.
    for k,l,r,s in product(range(1,7),range(1,7),[Q(-1),Q(-1,2),Q(1,2),Q(1)], [Q(-1),Q(-1,2),Q(1,2),Q(1)]):
        q=mul([Q(1)]+[Q(0)]*(k-1)+[-r], [Q(1)]+[Q(0)]*(l-1)+[-s])
        d0=len(q)-1
        m=max(j for j in range(d0) if q[j]!=0)
        polar=[(d0-j)*q[j] for j in range(d0)]
        assert max(j for j,x in enumerate(polar) if x!=0)==m
        gap+=1
        for j in range(d0):
            assert (d0-j)*abs(q[j])<=d0*comb(m,j)*abs(q[0])
            gap+=1
    print(f'PASS: {cubic} small disk cubic row checks; {quartic} exterior quartic row checks; {pair} small-fifth pair comparisons; {gap} polar gap comparisons')

def revision26_checks():
    from itertools import product
    cubic=quartic=sextic=scale=0
    grid=[Q(-1),Q(-2,3),Q(-1,2),Q(0),Q(1,2),Q(2,3),Q(1)]
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for a,b,c in product(grid,repeat=3):
        if abs(a*b*c)<=Q(8,27):
            assert abs(a*b+a*c+b*c)<=Q(7,3)
            assert abs(a+b+c)<=Q(8,3)
            cubic+=2
    for roots in product(grid,repeat=4):
        if 0 in roots: continue
        q=[Q(1)]
        for r in roots: q=mul(q,[Q(1),-r])
        if abs(q[3])<=Q(32,27)*abs(q[0]):
            assert abs(q[2])<=Q(14,3)*abs(q[0])
            assert 3*abs(q[1])<=Q(32,3)*abs(q[0])
            quartic+=2
        for u in [Q(i,16) for i in range(-15,16)]:
            a=mul([Q(0),-u,Q(1)],q)
            A,B,C,E=map(abs,(a[1],a[2],a[3],a[5]))
            # Conditional on the third row, not an assertion of bivalence.
            if E<=B/5 and C<=4*A+Q(53,15)*B:
                assert abs(a[4])<=16*A+10*B
                sextic+=1
    for m,p in product(range(1,7),range(1,13)):
        for k in range(1,p+1):
            for n in range(p+1,p+9):
                assert d(p,k,n)==Q(2*k*(n-p),n*n-k*k)*comb(n+p,p+k)*comb(n-k,p-k)
                assert d(p,k,n)<=d(m*p,m*k,m*n)
                scale+=2
    print(f'PASS: {cubic} two-thirds disk cubic rows; {quartic} exterior quartic rows; {sextic} conditional small-fifth fourth comparisons; {scale} Goodman scaling comparisons')

def revision27_checks():
    from itertools import product
    pair=ineq=lift=0
    grid=[Q(-1),Q(-2,3),Q(-1,2),Q(0),Q(1,2),Q(2,3),Q(1)]
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for roots in product(grid,repeat=4):
        q=[Q(1)]
        for r in roots: q=mul(q,[Q(1),-r])
        for t in [Q(i,42) for i in range(-14,15)]:
            a=mul([-t,Q(0),Q(1)],q)
            A,B,C,E=map(abs,(a[1],a[2],a[3],a[5]))
            if E<=A+B/7:
                assert C<=5*A+4*B
                pair+=1
                if abs(t)<=Q(3,14):
                    assert abs(q[3])<=Q(32,27)*abs(q[0])
                    assert abs(q[1])<=Q(14,3)*A+Q(32,9)*B
                    ineq+=2
    for m,p in product(range(1,7),range(1,7)):
        for n in range(p+1,p+7):
            b=[Q(j+1,j+2) for j in range(p)]
            row=sum(d(p,k,n)*b[k-1] for k in range(1,p+1))
            for r in range(m):
                N=m*n+r
                c={m*k:b[k-1] for k in range(1,p+1)}
                lifted=sum(d(m*p,j,N)*c.get(j,0) for j in range(1,m*p+1))
                assert (row if r==0 else 0)<=lifted
                lift+=1
    print(f'PASS: {pair} medium-fifth opposite-pair comparisons; {ineq} medium polar implications; {lift} sparse power row comparisons')

def revision28_checks():
    from itertools import product
    cubic=quartic=zero=weights=rows=0
    grid=[Q(-1),Q(-3,4),Q(-1,2),Q(0),Q(1,2),Q(3,4),Q(1)]
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for a,b,c in product(grid,repeat=3):
        if abs(a*b*c)<=Q(27,64):
            assert abs(a*b+a*c+b*c)<=Q(5,2)
            assert abs(a+b+c)<=Q(11,4)
            cubic+=2
    for roots in product(grid,repeat=4):
        q=[Q(1)]
        for r in roots: q=mul(q,[Q(1),-r])
        if abs(q[3])<=Q(27,16):
            assert abs(q[2])<=5
            assert 3*abs(q[1])<=11
            quartic+=2
        for u in [Q(i,20) for i in range(-19,20)]:
            a=mul([Q(0),-u,Q(1)],q)
            A,B,C,E=map(abs,(a[1],a[2],a[3],a[5]))
            if E<=A+B/7 and C<=5*A+4*B and B<=A:
                assert abs(a[4])<=16*A+10*B
                if abs(u)<=Q(3,8): assert abs(q[3])<=Q(32,27)
                elif abs(u)<=Q(1,2): assert abs(q[3])<=Q(27,16)
                zero+=1
    for p in range(1,33):
        for k in range(1,p+1):
            assert d(p,k,p+1)==Q(2*k*comb(2*p+1,p-k+1),p+k+1)
            assert d(p,k,p+1)>=p+2-k
            weights+=2
            for n in range(p+1,p+10):
                assert d(p,k,n)<=d(p,k,n+1)
                weights+=1
        for j in range(1,p+1):
            u=[Q(int(i==j)) for i in range(p+1)]
            M=W=u[0]
            for x in u[1:]:
                M+=x; W+=M
            assert M==sum(u) and W==sum((p+1-i)*x for i,x in enumerate(u))
            assert W+M<=d(p,j,p+1) and W<=d(p,j,p+2)
            rows+=2
    print(f'PASS: {cubic} three-quarter disk cubic checks; {quartic} exterior quartic rows; {zero} conditional medium-fifth zero-fiber comparisons; {weights} general weight comparisons; {rows} two-root row comparisons')

def revision29_checks():
    from itertools import product
    weights=rows=newton=simple=0
    for p in range(2,45):
        for k in range(1,p+1):
            assert 2*d(p,k,p+1)<=d(p,k,p+2)
            weights+=1
            if p>=3:
                r=p+1-k
                assert Q((r+1)*(r+2),2)<=d(p,k,p+1)
                assert r*r+2*r<=d(p,k,p+2)
                assert Q(r*(r+1),2)<=d(p,k,p+3)
                weights+=3
        for k in range(p+1):
            u=[Q(int(j==k)) for j in range(p+1)]
            M=W=u[0]; V=Q(0)
            for x in u[1:]:
                V+=W; M+=x; W+=M
            assert V==sum(Q((p-j)*(p+1-j),2)*x for j,x in enumerate(u))
            rows+=1
    # Gaussian rational arithmetic, normalized inverse-root factors.
    def add(x,y): return (x[0]+y[0],x[1]+y[1])
    def neg(x): return (-x[0],-x[1])
    def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def sq(x): return x[0]**2+x[1]**2
    grid=[(Q(1),Q(0)),(Q(-1),Q(0)),(Q(0),Q(1)),(Q(0),Q(-1)),(Q(3,5),Q(4,5)),(Q(1,2),Q(0)),(Q(-1,2),Q(1,2))]
    for degree in range(1,6):
        for roots in product(grid,repeat=degree):
            b=[(Q(1),Q(0))]
            for r in roots:
                c=[(Q(0),Q(0))]*(len(b)+1)
                for j,x in enumerate(b):
                    c[j]=add(c[j],x); c[j+1]=add(c[j+1],neg(mul(r,x)))
                b=c
            b=b+[(Q(0),Q(0))]*max(0,3-len(b))
            v=add(add(b[2],b[2]),neg(mul(b[1],b[1])))
            power=(Q(0),Q(0))
            for r in roots: power=add(power,mul(r,r))
            assert v==neg(power)
            assert sq(v)<=degree**2
            X=4*sq(b[2])-degree**2*(1+sq(b[1]))
            assert X<=0 or X*X<=4*degree**4*sq(b[1])
            newton+=3
            if degree==5:
                X=sq(b[2])-25-16*sq(b[1])
                assert X<=0 or X*X<=1600*sq(b[1])
                assert sq(b[3])<=100
                simple+=2
    print(f'PASS: {weights} three-root weight comparisons; {rows} second moment identities; {newton} exact Gaussian Newton comparisons; {simple} simple-zero sextic comparisons')

def revision30_checks():
    from itertools import product
    identities=annular=weights=0
    grid=[Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]
    # Normalized exterior factors, allowing a zero reciprocal as a degree drop.
    for degree in range(1,6):
        for roots in product(grid,repeat=degree):
            q=[Q(1)]
            for r in roots:
                c=[Q(0)]*(len(q)+1)
                for j,x in enumerate(q):
                    c[j]+=x; c[j+1]-=r*x
                q=c
            q += [Q(0)]*max(0,3-len(q))
            for u in [Q(-9,10),Q(-2,3),Q(-1,3),Q(0),Q(1,3),Q(2,3),Q(9,10)]:
                a1=-u*q[0]; a2=q[0]-u*q[1]; a3=q[1]-u*q[2]
                N=2*q[0]*q[2]-q[1]**2
                assert 2*q[0]*a3==q[1]*(q[0]+a2)-u*N
                assert 2*abs(a3)<=degree*(abs(q[0])+abs(a1)+abs(a2))
                identities+=2
                if degree==4 and abs(u)>=Q(2,3):
                    a4=q[2]-u*q[3]
                    assert abs(a3)<=5*abs(a1)+2*abs(a2)
                    assert abs(a4)<=16*abs(a1)+10*abs(a2)
                    annular+=2
    for p in range(1,36):
        for k in range(1,p+1):
            for n in range(p+1,p+12):
                assert d(p,k,n)>=1
                weights+=1
    print(f'PASS: {identities} zero-pair Newton identities and inequalities; {annular} outer-zero sextic comparisons; {weights} sparse-leading weight comparisons')

def revision31_checks():
    from itertools import product
    newton=rows=weights=relative=lift=0
    # Exact Gaussian rationals; squared moduli avoid floating-point comparisons.
    def add(x,y): return (x[0]+y[0],x[1]+y[1])
    def neg(x): return (-x[0],-x[1])
    def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def scale(k,x): return (k*x[0],k*x[1])
    def sq(x): return x[0]**2+x[1]**2
    def cube(x): return mul(mul(x,x),x)
    grid=[(Q(1),Q(0)),(Q(-1),Q(0)),(Q(0),Q(1)),(Q(0),Q(-1)),(Q(1,2),Q(1,2))]
    zero=(Q(0),Q(0)); one=(Q(1),Q(0))
    for degree in range(1,5):
        for roots in product(grid,repeat=degree):
            b=[one]
            for x in roots:
                c=[zero]*(len(b)+1)
                for j,y in enumerate(b):
                    c[j]=add(c[j],y); c[j+1]=add(c[j+1],neg(mul(x,y)))
                b=c
            b += [zero]*max(0,4-len(b))
            N2=add(scale(2,b[2]),neg(mul(b[1],b[1])))
            N3=add(add(cube(b[1]),scale(-3,mul(b[1],b[2]))),scale(3,b[3]))
            target=zero
            for x in roots: target=add(target,neg(cube(x)))
            assert N3==target and sq(N3)<=degree**2
            assert scale(6,b[3])==add(add(scale(2,N3),cube(b[1])),scale(3,mul(b[1],N2)))
            newton+=3
            if sq(b[1])<=4:
                v=36*sq(b[3])-4*degree**2-(3*degree+4)**2*sq(b[1])
                assert v<=0 or v*v<=16*degree**2*(3*degree+4)**2*sq(b[1])
                newton+=1
    # Exact real factors of degree seven, including repeated roots.
    for roots in product([Q(-1),Q(1,2),Q(1)],repeat=7):
        b=[Q(1)]
        for x in roots:
            c=[Q(0)]*(len(b)+1)
            for j,y in enumerate(b): c[j]+=y; c[j+1]-=x*y
            b=c
        for n in range(3,9):
            assert abs(b[n-1])<=d(2,1,n)+d(2,2,n)*abs(b[1])
            rows+=1
    for p in range(1,31):
        for n in range(p+1,p+13):
            assert d(p,p,n)==comb(n+p-1,n-p)
            for degree in [0,p,3*p,n+2*p-1]:
                assert comb(max(0,degree-p),n-p)<=d(p,p,n)
                weights+=1
    for roots in product([Q(-1),Q(0),Q(1,2),Q(1)],repeat=4):
        b=[Q(1)]
        for x in roots:
            c=[Q(0)]*(len(b)+1)
            for j,y in enumerate(b): c[j]+=y; c[j+1]-=x*y
            b=c
        for u in [Q(i,20) for i in range(-19,20) if i]:
            A=abs(u); B=abs(b[0]-u*b[1]); C=abs(b[1]-u*b[2]); H=abs(b[2]-u*b[3])
            if 2*A<=abs(u)*(3*A+2*B):
                assert C<=5*A+4*B
                relative+=1
                # The balanced fourth bound requires bivalence.
                if abs(u)>=Q(1,2):
                    assert H<=16*A+10*B
                    relative+=1
    for m in range(1,9):
        for p in range(2,12):
            b=[Q(j*j-2*j) for j in range(p+4)]
            c=[Q(0)]*(m*(len(b)-1)+1)
            for j,x in enumerate(b): c[m*j]=x
            assert [c[m*j] for j in range(len(b))]==b
            assert all(c[j]==0 for j in range(len(c)) if j%m)
            lift+=2
            for n in range(p+1,p+4):
                assert sum(d(p,k,n)*abs(b[k]) for k in range(1,p+1))<=sum(d(m*p,k,m*n)*abs(c[k]) for k in range(1,m*p+1))
                lift+=1
    print(f'PASS: {newton} exact cubic Newton checks; {rows} simple-zero degree-eight comparisons; {weights} saturated-origin weight comparisons; {relative} relative-zero comparisons; {lift} sparse power lift comparisons')

def revision32_checks():
    from itertools import product
    newton=rows=polar=0
    def add(x,y): return (x[0]+y[0],x[1]+y[1])
    def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def scale(k,x): return (k*x[0],k*x[1])
    def power(x,k):
        a=(Q(1),Q(0))
        for _ in range(k): a=mul(a,x)
        return a
    def sq(x): return x[0]**2+x[1]**2
    zero=(Q(0),Q(0)); one=(Q(1),Q(0))
    grid=[(Q(1),Q(0)),(Q(-1),Q(0)),(Q(0),Q(1)),(Q(0),Q(-1)),(Q(1,2),Q(1,2))]
    # Multisets avoid redundant permutations of the same polynomial.
    from itertools import combinations_with_replacement
    for degree in range(1,9):
        for roots in combinations_with_replacement(grid,degree):
            b=[one]
            for x in roots:
                c=[zero]*(len(b)+1)
                for j,y in enumerate(b):
                    c[j]=add(c[j],y); c[j+1]=add(c[j+1],scale(-1,mul(x,y)))
                b=c
            b += [zero]*max(0,5-len(b))
            a,c,e,f=b[1:5]
            N=add(scale(2,c),scale(-1,power(a,2)))
            M=add(add(power(a,3),scale(-3,mul(a,c))),scale(3,e))
            K=add(add(add(add(scale(4,f),scale(-4,mul(a,e))),scale(-2,power(c,2))),scale(4,mul(power(a,2),c))),scale(-1,power(a,4)))
            target=zero
            for x in roots: target=add(target,scale(-1,power(x,4)))
            assert K==target and sq(K)<=degree**2
            rhs=add(add(add(add(power(a,4),scale(6,mul(power(a,2),N))),scale(3,power(N,2))),scale(8,mul(a,M))),scale(6,K))
            assert scale(24,f)==rhs
            newton+=3
            if sq(a)<=4:
                assert sq(f)<=24**2
                newton+=1
            if sq(a)<=16:
                v=36*sq(e)-4*degree**2-(3*degree+16)**2*sq(a)
                assert v<=0 or v*v<=16*degree**2*(3*degree+16)**2*sq(a)
                newton+=1
            for n in range(3,degree+2):
                A=d(2,1,n); B=d(2,2,n)
                v=sq(b[n-1])-A*A-B*B*sq(a)
                assert v<=0 or v*v<=4*A*A*B*B*sq(a)
                rows+=1
    for p in range(1,21):
        for m in range(2*p):
            for degree in (m+1,m+2,m+10,m+100):
                for j in range(1,m+1):
                    assert comb(m,j)*degree<=(degree-j)*comb(m+1,j)
                    assert comb(m+1,j)<=d(p,p,p+j)
                    polar+=2
                assert 1<=d(p,p,p+degree)
                polar+=1
    print(f'PASS: {newton} fourth Newton and scaled third checks; {rows} simple-zero degree-nine comparisons; {polar} polar gap weight checks')

def revision33_checks():
    from itertools import combinations_with_replacement
    def add(x,y): return (x[0]+y[0],x[1]+y[1])
    def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def scale(k,x): return (k*x[0],k*x[1])
    def power(x,k):
        out=(Q(1),Q(0))
        for _ in range(k): out=mul(out,x)
        return out
    def sq(x): return x[0]**2+x[1]**2
    zero=(Q(0),Q(0)); one=(Q(1),Q(0))
    grid=[one,(-Q(1),Q(0)),(Q(0),Q(1)),(Q(0),-Q(1)),(Q(1,2),Q(1,2))]
    us=[zero,(Q(1,4),Q(0)),(Q(2,5),Q(0)),(Q(1,2),Q(1,2)),(Q(-3,4),Q(0))]
    identity=relative=polar=0
    for degree in range(1,7):
        for roots in combinations_with_replacement(grid,degree):
            b=[one]
            for x in roots:
                c=[zero]*(len(b)+1)
                for j,y in enumerate(b):
                    c[j]=add(c[j],y); c[j+1]=add(c[j+1],scale(-1,mul(x,y)))
                b=c
            b += [zero]*max(0,4-len(b))
            q1,q2,q3=b[1:4]
            N=add(scale(2,q2),scale(-1,power(q1,2)))
            M=add(add(power(q1,3),scale(-3,mul(q1,q2))),scale(3,q3))
            for u in us:
                a2=add(one,scale(-1,mul(u,q1)))
                a4=add(q2,scale(-1,mul(u,q3)))
                rhs=add(add(mul(add(scale(2,one),a2),power(q1,2)),scale(3,mul(a2,N))),scale(-2,mul(u,M)))
                assert scale(6,a4)==rhs
                assert sq(q1)<=degree**2 and sq(N)<=degree**2 and sq(M)<=degree**2
                identity+=4
                if u[1]==a2[1]==a4[1]==0:
                    A=abs(u[0]); B=abs(a2[0]); C=abs(a4[0])
                    assert 6*C<=degree**2*(2+B)+3*degree*B+2*degree*A
                    identity+=1
                    if degree==4 and A>0 and 2*A<=A*(3*A+2*B):
                        assert C<=16*A+10*B
                        relative+=1
    for degree in range(8,81):
        for m in range(7):
            assert m*degree<=10*(degree-2)
            assert m*(degree-1)<=8*(degree-2)
            assert 2*m*degree<=96*(degree-3)
            assert (3*m+4)*(degree-1)<=60*(degree-3)
            polar+=4
            for j in range(1,m+1):
                assert degree*comb(m,j)<=(degree-j)*35
                polar+=1
            b=[Q(0)]*(degree+1); b[0]=Q(1); b[degree]=Q(1,4)
            for j in range(1,m+1): b[j]=Q((-1)**j,4*max(1,m))
            assert sum(map(abs,b[1:]))<=1
            for n in range(3,degree+2):
                assert abs(b[n-1])<=d(2,1,n)+d(2,2,n)*abs(b[1])
                polar+=1
    print(f'PASS: {identity} zero-pair fourth Newton identities and root comparisons; {relative} relative-zero fourth comparisons; {polar} small-polar degree-independent comparisons')

def revision34_checks():
    from itertools import combinations_with_replacement
    weights=rows=newton=polar=0
    for p in range(1,15):
        for k in range(1,p+1):
            for n in range(p+1,p+26):
                assert d(p,k,n)>=n
                weights+=1
            for N in range(p+2,p+23):
                assert N-k<=d(p,k,N-1)
                assert N-1-k<=d(p,k,N)
                rows+=2
    # Exact rational exterior factors, with repetitions and sign cancellations.
    grid=[Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]
    for deg in range(1,9):
        for roots in combinations_with_replacement(grid,deg):
            b=[Q(1)]
            for x in roots:
                c=[Q(0)]*(len(b)+1)
                for j,v in enumerate(b): c[j]+=v; c[j+1]-=x*v
                b=c
            b += [Q(0)]*max(0,5-len(b))
            B=abs(b[1])
            if B<=2:
                assert abs(b[4])<=10+7*B
                newton+=1
    # Exact majorant implications; not assertions of valence for test polynomials.
    for deg in range(9,81):
        for m in range(8):
            assert m*deg<=10*(deg-2)
            assert m*(deg-1)<=8*(deg-2)
            assert 2*m*deg<=96*(deg-3)
            assert (3*m+16)*(deg-1)<=60*(deg-3)
            assert 10*deg<=35*(deg-4)
            assert 7*(deg-1)<=20*(deg-4)
            polar+=6
            for n in range(6,deg+2):
                assert comb(m+1,n-1)<=d(2,1,n)
                polar+=1
    print(f'PASS: {weights} target-index weights; {rows} sparse two-tail row comparisons; {newton} fourth Newton linear comparisons; {polar} seven-polar comparisons')

def revision35_checks():
    from itertools import combinations_with_replacement
    ratio=sextic=lift=0
    grid=[Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]
    for degree in range(1,7):
        for roots in combinations_with_replacement(grid,degree):
            b=[Q(1)]
            for x in roots:
                z=[Q(0)]*(len(b)+1)
                for j,v in enumerate(b): z[j]+=v; z[j+1]-=x*v
                b=z
            b += [Q(0)]*max(0,4-len(b))
            c=abs(b[1])
            for u in [Q(-3,4),Q(-1,4),Q(0),Q(1,4),Q(3,4)]:
                A=abs(u*b[0]); B=abs(b[0]-u*b[1]); C=abs(b[1]-u*b[2]); F=abs(b[2]-u*b[3])
                assert 2*C<=(c*c+degree)*A+2*c*B
                assert 6*F<=(2*c**3+2*degree)*A+(3*c*c+3*degree)*B
                ratio+=2
                if degree==4 and c<=Q(12,5):
                    assert C<=5*A+4*B and F<=16*A+10*B
                    sextic+=2
    # Weight transfer for the two initial coefficients in the sextic and
    # arbitrary-degree polar lift. No sample is asserted to be multivalent.
    for m in range(1,9):
        for n in range(3,21):
            for k in (1,2):
                assert d(2,k,n)<=d(2*m,k*m,n*m)
                lift+=1
    print(f'PASS: {ratio} zero-pair ratio comparisons; {sextic} restricted sextic comparisons; {lift} expanded row comparisons')

def revision36_checks():
    recurrence=quadratic=three_tail=adaptive=two_zero=0
    for p in range(2,14):
        for k in range(1,p+1):
            for n in range(p+1,p+32):
                assert d(p,k,n+1)*(n-p)*((n+1)**2-k*k)==d(p,k,n)*(n+p+1)*(n*n-k*k)
                recurrence+=1
                if n>=p+2:
                    assert (n-k)*(n+1-k)<=d(p,k,n)
                    quadratic+=1
            for q in range(p+1,p+21):
                r=q+1-k
                assert Q((r+1)*(r+2),2)<=d(p,k,q+1)
                assert r*(r+2)<=d(p,k,q+2)
                assert Q(r*(r+1),2)<=d(p,k,q+3)
                three_tail+=3
    # Sufficient adaptive threshold and the fourth-row case split.
    for c in (Q(i,12) for i in range(49)):
        for A in (Q(i,4) for i in range(9)):
            for B in (Q(i,4) for i in range(13)):
                if (c*c-6)*A<=(8-2*c)*B:
                    assert (c*c+4)*A+2*c*B<=2*(5*A+4*B)
                    if B>=A:
                        assert 20*A+6*B<=16*A+10*B
                    else:
                        assert c<=3
                        assert (2*c**3+8)*A+(3*c*c+12)*B<=6*(16*A+10*B)
                    adaptive+=2
    # Exact exterior reciprocal products. Real rational roots here are
    # sampled independently of the earlier complex Newton identity tests.
    from itertools import combinations_with_replacement
    roots=[Q(-1),Q(-2,3),Q(-1,3),Q(0),Q(1,3),Q(2,3),Q(1)]
    for degree in range(7):
        for xs in combinations_with_replacement(roots,degree):
            b=[Q(1)]
            for x in xs:
                a=[Q(0)]*(len(b)+1)
                for j,z in enumerate(b):
                    a[j]+=z; a[j+1]-=x*z
                b=a
            b += [Q(0)]*(9-len(b))
            if abs(b[1])>2*abs(b[0]): continue
            for u in (Q(-1),Q(-1,3),Q(0),Q(1,3),Q(1)):
                A=abs(u*b[0]); B=abs(b[0]-u*b[1])
                assert abs(b[0])<=B+2*A
                for n in range(3,9):
                    an=b[n-2]-u*b[n-1]
                    assert abs(an)<=d(2,1,n)*A+d(2,2,n)*B
                    two_zero+=1
    print(f'PASS: {recurrence} target recurrence identities; {quadratic} quadratic weight comparisons; {three_tail} three-tail rows; {adaptive} adaptive sextic comparisons; {two_zero} degree-eight zero-pair comparisons')

def revision37_checks():
    from itertools import combinations_with_replacement, product
    moment=weights=four_root=two_zero=0
    def prefix(b): return [sum(b[:i+1]) for i in range(len(b))]
    def mass(b): return sum(b)
    def first(b): return sum((len(b)-j)*x for j,x in enumerate(b))
    def second(b): return sum(Q((len(b)-j)*(len(b)-j-1),2)*x for j,x in enumerate(b))
    def row_weights(r):
        K=Q(r*(r+1)*(r+2),6); V=Q(r*(r-1),2)
        return (K+V+4*r-1,3*K+2*V+3*r,3*K+V+r,K)
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for p in range(1,31):
        for k in range(p+1):
            b=[Q(0)]*(p+1); b[k]=Q(1)
            v=prefix(prefix(b)); M=mass(b); W=first(b); V=second(b); K=first(v)
            assert first(prefix(b))==V+W and mass(prefix(b))==W
            assert K==sum(Q((p+1-j)*(p+2-j)*(p+3-j),6)*x for j,x in enumerate(b))
            moment+=3
            base=v+[first(v)+mass(v),first(v),Q(0),Q(0)]
            restore=lambda x:[x[0]]+[x[i-1]+x[i] for i in range(1,len(x))]
            result=restore(restore(base))
            assert tuple(result[p+1:p+5])==row_weights(p+1-k)
            moment+=4
    for p in range(4,81):
        for k in range(1,p+1):
            r=p+1-k
            assert d(p,k,p+2)>=3*d(p,k,p+1)
            weights+=1
            for i,w in enumerate(row_weights(r),1):
                assert w<=d(p,k,p+i)
                weights+=1
    # Exact products with four nonzero reciprocal exterior roots and a
    # polynomial factor of degree p. These verify the four-row majorant
    # independently of any numerical multivalence classification.
    roots=[Q(-1),Q(-2,3),Q(-1,3),Q(1,3),Q(2,3),Q(1)]
    for xs in combinations_with_replacement(roots,4):
        E=[Q(1)]
        for x in xs: E=mul(E,[Q(1),-x])
        for p in (2,3,4,5,7):
            for a,c in product((Q(-1),Q(0),Q(1)),repeat=2):
                R=[Q(0)]*(p+1);R[1]=a;R[p]=c
                P=mul(E,R)
                for l in range(1,5):
                    majorant=sum(row_weights(p+1-j)[l-1]*abs(P[j]) for j in range(p+1))
                    assert abs(P[p+l])<=majorant
                    if p>=4: assert majorant<=sum(d(p,j,p+l)*abs(P[j]) for j in range(1,p+1))
                    four_root+=1
    # Test the complete degree-nine two-zero structural class with exact
    # rational reciprocal products, independently of a valence hypothesis.
    for degree in range(8):
        for xs in combinations_with_replacement(roots,degree):
            b=[Q(1)]
            for x in xs: b=mul(b,[Q(1),-x])
            b += [Q(0)]*(10-len(b))
            if abs(b[1])>Q(3,2)*abs(b[0]): continue
            for u in (Q(-1),Q(-1,3),Q(0),Q(1,3),Q(1)):
                A=abs(u*b[0]);B=abs(b[0]-u*b[1])
                for n in range(3,10):
                    assert abs(b[n-2]-u*b[n-1])<=d(2,1,n)*A+d(2,2,n)*B
                    two_zero+=1
    print(f'PASS: {moment} four-block moment identities; {weights} general four-row weight comparisons; {four_root} four-exterior-root comparisons; {two_zero} degree-nine zero-pair comparisons')

def revision38_checks():
    from itertools import combinations_with_replacement, product
    trivalent=ten=localized=0
    # Exact four-block weights, including the conditional first row.
    weights=((24,12,4),(45,20,6),(36,15,4),(10,4,1))
    for A,B,C in product(range(11),repeat=3):
        for n,w in enumerate(weights,4):
            if n==4 and 5*A>B+C: continue
            assert sum(x*y for x,y in zip(w,(A,B,C)))<=sum(d(3,k,n)*v for k,v in enumerate((A,B,C),1))
            trivalent+=1
    # Exact real-rational quotient factors. Complex Newton identities were
    # separately tested in earlier revisions.
    roots=[Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]
    def mul(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for degree in range(9):
        for xs in combinations_with_replacement(roots,degree):
            q=[Q(1)]
            for x in xs: q=mul(q,[Q(1),-x])
            q += [Q(0)]*(11-len(q))
            if abs(q[1])>Q(1,2): continue
            assert abs(q[3])<=5 and abs(q[4])<=Q(27,2)
            for u in (Q(-1),Q(-1,3),Q(0),Q(1,3),Q(1)):
                A=abs(u*q[0]);B=abs(q[0]-u*q[1])
                for n in range(3,11):
                    assert abs(q[n-2]-u*q[n-1])<=d(2,1,n)*A+d(2,2,n)*B
                    ten+=1
    # Test the numerical exclusions used in the localization, not valence.
    for c0 in range(41):
        c=Q(c0,10)
        for a,b in product(range(8),repeat=2):
            if (c*c-6)*a<=(8-2*c)*b:
                assert (c*c+4)*a/2+c*b<=5*a+4*b
                if b<a:
                    assert (2*c**3+8)*a/6+(3*c*c+12)*b/6<=16*a+10*b
                localized+=1
    print(f'PASS: {trivalent} trivalent row comparisons; {ten} degree-ten zero-pair comparisons; {localized} adaptive localization comparisons')

def revision39_checks():
    from itertools import product, combinations_with_replacement
    def choose(n,k): return comb(n,k) if 0<=k<=n else 0
    budget=gap=triv=pair=radius=0
    # Each polar step consumes one unit of budget, uniformly in degree.
    for m in range(12):
        for j in range(1,16):
            for degree in range(m+j+2,m+j+20):
                assert degree*choose(m+j,j)<=(degree-j)*choose(m+j+1,j)
                budget+=1
    # Exterior polynomials from strictly dominant constants, with gaps.
    # The polar sequence removes exactly one nonzero leading term per step.
    for p in range(2,8):
        for r in range(1,2*p):
            m=2*p-1-r
            for stride in (2,5,11):
                for delta in (1,3,7):
                    a=[Q(1)]+[Q((-1)**j,4*(m+r+2)) for j in range(1,m+2)]
                    for i in range(r):
                        k=m+1+(i+1)*stride+delta
                        a += [Q(0)]*(k+1-len(a));a[k]=Q(1,4*(m+r+2))
                    assert sum(map(abs,a[1:]))<1
                    s=a[:]
                    for _ in range(r):
                        s=[(len(s)-1-i)*x for i,x in enumerate(s[:-1])]
                        while len(s)>1 and not s[-1]:s.pop()
                    assert len(s)-1<=m+1
                    for j in range(1,len(a)):
                        assert abs(a[j])<=choose(m+r+j,j)*abs(a[0])
                        assert abs(a[j])<=d(p,p,p+j)*abs(a[0])
                        gap+=1
    # Exact comparisons for the simple-zero third Newton and higher rows.
    for degree in range(9):
        for xs in combinations_with_replacement((Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)),degree):
            a=[Q(1)]
            for x in xs:
                b=[Q(0)]*(len(a)+1)
                for i,v in enumerate(a): b[i]+=v;b[i+1]-=x*v
                a=b
            a += [Q(0)]*(10-len(a))
            for n in range(4,10):
                assert abs(a[n-1])<=sum(d(3,k,n)*abs(a[k-1]) for k in range(1,4))
                triv+=1
    # Numerical domination in both trivalent zero-pair regions.
    for A,B,C in product(range(13),repeat=3):
        assert ((2*Q(13,4)**3+10)*A+(3*Q(13,4)**2+15)*B)/6<=14*A+14*B+6*C
        assert (50*Q(37,25)*A+40*B+10*A)/6<=14*A+14*B+6*C
        pair+=2
    # Verify the small-radius fourth-row comparison including equality.
    for U in range(1,31):
        for t in range(21):
            T=Q(t,140);A=T*U
            B=max(Q(0),U-4*A)
            assert 6*U+4*A<=16*A+10*B
            radius+=1
    print(f'PASS: {budget} polar budget steps; {gap} iterated sparse polar comparisons; {triv} trivalent simple-zero rows; {pair} trivalent pair comparisons; {radius} small-radius fourth rows')

def revision40_checks():
    cubic = sparse = cross = fourth = triple = 0
    for p in range(4,19):
        for k in range(1,p+1):
            for n in range(p+2,p+26):
                x=n-k; y=n+k; t=n-p; v=n+p+1
                assert t*(x+1)*(x+3)*(y+1)<=v*x*x*y
                assert Q(x*(x+1)*(x+2),2)<=d(p,k,n)
                cubic+=1; cross+=1
            for q in range(p+1,p+16):
                r=q+1-k; K=Q(r*(r+1)*(r+2),6); V=Q(r*(r-1),2)
                for j,w in enumerate((K+V+4*r-1,3*K+2*V+3*r,3*K+V+r,K),1):
                    assert w<=d(p,k,q+j)
                    sparse+=1
    for U in range(1,13):
        for a in range(0,25):
            A=Q(a,7)
            for b in range(0,20):
                B=Q(b,5)
                if 4*U<=11*A+4*B:
                    assert 32*U+28*B+8*A<=6*(16*A+10*B)
                    fourth+=1
                assert (2*Q(7,2)**3+8)*A+(3*Q(7,2)**2+12)*B<=6*(16*A+10*B)
                fourth+=1
    # Exact real rational reciprocal roots; exterior products can have repeated roots.
    from itertools import combinations_with_replacement
    vals=[Q(i,4) for i in range(-4,5)]
    for roots in combinations_with_replacement(vals,4):
        q=[Q(1)]
        for x in roots:
            q=[(q[j] if j<len(q) else Q(0))-(x*q[j-1] if j else Q(0)) for j in range(len(q)+1)]
        U=abs(q[0]); L=abs(q[1]); c=Q(13,10)
        if L>c*U: continue
        assert 2*abs(q[2])<=(c*c+4)*U
        for u in vals[1:-1]:
            for v in vals[1:-1]:
                a1=u*v*q[0]; a2=-(u+v)*q[0]+u*v*q[1]
                a3=q[0]-(u+v)*q[1]+u*v*q[2]
                a4=q[1]-(u+v)*q[2]+u*v*q[3]
                A,B,C=map(abs,(a1,a2,a3))
                assert abs(u+v)*U<=B+c*A
                assert U<=C+c*B+Q(907,200)*A
                assert abs(a4)<=14*A+14*B+6*C
                triple+=1
    print(f'PASS: {cross} cubic recurrence cross checks; {cubic} cubic weight comparisons; {sparse} four sparse rows; {fourth} fourth-region comparisons; {triple} triple-zero comparisons')

def revision41_checks():
    weights = previous = moments = envelopes = tail = centers = crossings = 0
    def prefix(b):
        out=[]; t=Q(0)
        for a in b: t+=a; out.append(t)
        return out
    def restore(b): return [b[0]]+[b[i-1]+b[i] for i in range(1,len(b))]
    def five_rows(p,b):
        v=b[:]
        for _ in range(3): v=prefix(v)
        M=sum(v[:p+1]); W=sum((p+1-j)*v[j] for j in range(p+1))
        z=v[:p+1]+[W+M,W,0,0,0]
        for _ in range(3): z=restore(z)
        return z[p+1:p+6]
    def row_weights(r):
        M=1; W=r; V=Q(r*(r-1),2); K=Q(r*(r+1)*(r+2),6); H=Q(r*(r+1)*(r+2)*(r+3),24)
        return (H+K+7*V+2*W+M,4*H+3*K+4*V+3*W,6*H+3*K+V+W,4*H+K,H)
    for p in range(2,36):
        for k in range(p+1):
            b=[Q(j==k) for j in range(p+6)]
            r=p+1-k; ws=row_weights(r)
            assert five_rows(p,b)==list(ws); moments+=5
            vv=prefix(prefix(prefix(b)))
            assert sum((p+1-j)*vv[j] for j in range(p+1))==comb(r+3,4); moments+=1
            if k==0: continue
            assert r*d(p,k,p+1)==2*k*comb(2*p+1,r-1); previous+=1
            if p>=6:
                assert 6*d(p,k,p+1)<=d(p,k,p+2); previous+=1
                for i,w in enumerate(ws,1):
                    assert w<=d(p,k,p+i); weights+=1
            elif p in (4,5):
                for i,w in enumerate(ws[1:],2):
                    assert w<=d(p,k,p+i); tail+=1
    for p in range(2,9):
        for pattern in range(1,12):
            b=[Q((j*pattern+3)%11,7) for j in range(p+1)]+[Q(0)]*5
            exp=[sum(row_weights(p+1-k)[i]*b[k] for k in range(p+1)) for i in range(5)]
            assert five_rows(p,b)==exp; moments+=5
            # Construct polynomials with five exterior reciprocal factors and arbitrary initial quotient.
            for t in range(1,12):
                q=[Q((j*t+pattern)%9-4,5) for j in range(p+1)]
                for x in [Q(((t+i*pattern)%9)-4,4) for i in range(5)]:
                    q=[(q[j] if j<len(q) else Q(0))-(x*q[j-1] if j else Q(0)) for j in range(len(q)+1)]
                env=five_rows(p,list(map(abs,q)))
                for i,w in enumerate(env,1):
                    assert abs(q[p+i])<=w; envelopes+=1
    # Exact centered saturated jets. P(z)-P(c) has a double root at c,
    # and all remaining zeros of that fiber are exterior to the original disk.
    for c in [Q(i,8) for i in range(-6,7)]:
        rad=1-abs(c)
        for pattern in range(1,24):
            # local normalized exterior roots (original roots at ±1, ±2)
            roots=[Q([1,-1,2,-2][(pattern+i)%4]) for i in range(4)]
            q=[Q(1)]
            for a in roots:
                v=(a-c)/rad
                assert abs(v)>=1
                q=[(q[j] if j<len(q) else Q(0))-(q[j-1]/v if j else Q(0)) for j in range(len(q)+1)]
            for j in range(1,5):
                assert abs(q[j])<=comb(4,j)*abs(q[0]); centers+=1
    g=lambda x:x*(x-Q(1,4))*(1+x)**4
    nodes=[Q(-3,4),Q(-1,2),Q(0),Q(1,2)]; level=Q(1,256)
    for a,b in zip(nodes,nodes[1:]):
        assert -1<a<b<1 and (g(a)-level)*(g(b)-level)<0; crossings+=1
    # The same explicit exterior-zero configuration violates two Goodman
    # rows, so the full fiber test is essential.
    a=[Q(0),-Q(1,4),Q(0),Q(5,2),Q(5),Q(15,4),Q(1)]
    for x in nodes+[Q(i,16) for i in range(-16,17)]:
        assert sum(v*x**j for j,v in enumerate(a))==g(x); crossings+=1
    for n in (3,4):
        assert abs(a[n])>sum(d(2,k,n)*abs(a[k]) for k in (1,2)); crossings+=1
    print(f'PASS: {moments} five-block moment comparisons; {previous} first/second weight identities; {weights} five-row weights; {tail} low-valence tail weights; {envelopes} exterior-factor comparisons; {centers} centered saturated rows; {crossings} exact crossing/obstruction checks')

def revision42_checks():
    from itertools import product
    deficits = {4:(64,5,-6,-3),5:(54,-59,-57,-23,-5)}
    weights = lambda r: Q(r*(r+1)*(r+2)*(r+3),24)+Q(r*(r+1)*(r+2),6)+7*Q(r*(r-1),2)+2*r+1
    identities=balanced=crossings=0
    for p, delta in deficits.items():
        w=[weights(p+1-k) for k in range(1,p+1)]
        target=[d(p,k,p+1) for k in range(1,p+1)]
        assert tuple(x-y for x,y in zip(w,target))==delta
        for a in product(range(5),repeat=p):
            gap=sum(x*y for x,y in zip(delta,a))
            assert sum(x*y for x,y in zip(w,a))-sum(x*y for x,y in zip(target,a))==gap
            identities+=1
            if gap<=0:
                assert sum(x*y for x,y in zip(w,a))<=sum(x*y for x,y in zip(target,a))
                balanced+=1
    for i in range(257):
        u=Q(i,1024)
        g=lambda x:x*(x-u)*(1+x)**4
        nodes=[Q(-3,4),Q(-1,2),Q(0),Q(1,2)]
        for a,b in zip(nodes,nodes[1:]):
            assert (g(a)-Q(1,256))*(g(b)-Q(1,256))<0
            crossings+=1
    print(f'PASS: {identities} exact five-row deficit identities; {balanced} balanced-jet implications; {crossings} parametric sextic crossing checks')

def revision43_checks():
    from itertools import product
    from math import comb
    deficits={6:(473,-72,-181,-104,-32,-6),7:(74,-1100,-1138,-662,-246,-57,-8)}
    def six_rows(p,b):
        v=b[:p+1]
        for _ in range(4): v=[sum(v[:j+1]) for j in range(len(v))]
        M=sum(v); W=sum((p+1-j)*v[j] for j in range(p+1))
        v=v+[W+M,W,0,0,0,0]
        for _ in range(4): v=[v[0]]+[v[j-1]+v[j] for j in range(1,len(v))]
        return v[p+1:]
    weights=balanced=perturb=0
    for p in (6,7,8):
        rows=[six_rows(p,[Q(j==k) for j in range(p+1)]) for k in range(1,p+1)]
        for k,row in enumerate(rows,1):
            for i,w in enumerate(row,1):
                if i==1 and p in deficits:
                    assert w-d(p,k,p+i)==deficits[p][k-1]
                else: assert w<=d(p,k,p+i)
                weights+=1
        for b in product(range(3),repeat=p):
            actual=six_rows(p,[Q(0)]+list(map(Q,b)))
            target=[sum(d(p,k,p+i)*b[k-1] for k in range(1,p+1)) for i in range(1,7)]
            if p in deficits:
                gap=sum(x*y for x,y in zip(deficits[p],b))
                assert actual[0]-target[0]==gap
                if gap<=0: assert actual[0]<=target[0]
            else: assert actual[0]<=target[0]
            assert all(x<=y for x,y in zip(actual[1:],target[1:]))
            balanced+=1
    nodes=[Q(-3,4),Q(-1,2),Q(0),Q(1,2)]
    w=Q(1,256); eps=Q(1,2048)
    for i in range(257):
        u=Q(4*i,11*256)
        vals=[x*(x-u)*(1+x)**4 for x in nodes]
        for signs in product((-1,1),repeat=4):
            v=[a+s*eps for a,s in zip(vals,signs)]
            assert v[0]<w<v[1] and v[2]<w<v[1] and v[2]<w<v[3]
            perturb+=3
    print(f'PASS: {weights} six-factor weight comparisons; {balanced} six-factor jet comparisons; {perturb} uniform perturbation crossing comparisons')


def revision44_checks():
    from itertools import product
    def envelope(p,t,k):
        v=[Q(j==k) for j in range(p+1)]
        for _ in range(t-2): v=[sum(v[:j+1]) for j in range(len(v))]
        M=sum(v); W=sum((p+1-j)*v[j] for j in range(p+1))
        v=v+[W+M,W]+[Q(0)]*(t-2)
        for _ in range(t-2): v=[v[0]]+[v[j-1]+v[j] for j in range(1,len(v))]
        return v[p+1:]
    def six_weight(r):
        r=Q(r)
        return [r**5/120+r**4/8+73*r**3/24-r**2/8+79*r/20-1,
                r**5/24+7*r**4/12+103*r**3/24+77*r**2/12+11*r/3,
                r**5/12+13*r**4/12+21*r**3/4+107*r**2/12+14*r/3,
                r**5/12+r**4+49*r**3/12+13*r**2/2+10*r/3,
                r**5/24+11*r**4/24+41*r**3/24+61*r**2/24+5*r/4,
                r**5/120+r**4/12+7*r**3/24+5*r**2/12+r/5]
    finite=identity=uniform=balance=crossings=0
    deficit=(3041,-2486,-3714,-2596,-1180,-360,-71,-9)
    for p,t in [(9,6),(9,7),(8,7)]:
        for k in range(1,p+1):
            for i,w in enumerate(envelope(p,t,k),1):
                if (p,t,i)==(8,7,1): assert w-d(p,k,p+i)==deficit[k-1]
                else: assert w<=d(p,k,p+i)
                finite+=1
    for p in range(6,41):
        for k in range(1,p+1):
            weights=six_weight(p+1-k)
            assert weights==envelope(p,6,k)
            identity+=6
            if p>=10:
                assert 10*d(p,k,p+1)<=d(p,k,p+2)
                assert all(w<=10*weights[0] for w in weights[1:])
                assert all(w<=d(p,k,p+i) for i,w in enumerate(weights,1))
                uniform+=12
    w=[envelope(8,7,k)[0] for k in range(1,9)]
    targets=[d(8,k,9) for k in range(1,9)]
    for a in product(range(3),repeat=8):
        gap=sum(x*y for x,y in zip(deficit,a))
        assert sum(x*y for x,y in zip(w,a))-sum(x*y for x,y in zip(targets,a))==gap
        if gap<=0: assert sum(x*y for x,y in zip(w,a))<=sum(x*y for x,y in zip(targets,a))
        balance+=1
    # Boundary crossing works for the entire radius, arbitrary positive power,
    # and factors with additional exterior real roots (positive on (-1,1)).
    for j in range(128):
        u=Q(j,128); t=(1+u)/2
        for m in range(1,9):
            for c in (Q(0),Q(1,2),Q(1)):
                g=lambda x:x*(x-u)*(1+x)**m*(1-c*x)
                vals=[g(x) for x in (-Q(1),-Q(1,2),Q(0),t)]
                level=min(vals[1],vals[3])/2
                assert vals[0]<level<vals[1] and vals[2]<level<vals[1] and vals[2]<level<vals[3]
                crossings+=3
    print(f'PASS: {finite} finite seven/six-factor weights; {identity} closed-form six-factor identities; {uniform} uniform weight comparisons; {balance} balanced jet identities; {crossings} full-radius crossing checks')

def revision45_checks():
    from math import comb
    from random import Random
    rng = Random(45)
    def prefix(b):
        out=[]; acc=Q(0)
        for x in b:
            acc+=x; out.append(acc)
        return out
    def envelope(p,b):
        v=list(b)
        for _ in range(4): v=prefix(v)
        M=sum(v); W=sum((p+1-j)*v[j] for j in range(p+1))
        v=v+[W+M,W]+[Q(0)]*4
        for _ in range(4): v=[v[0]]+[v[j-1]+v[j] for j in range(1,len(v))]
        return v[p+1:]
    def weights(r):
        r=Q(r)
        return [r**5/120+r**4/8+73*r**3/24-r**2/8+79*r/20-1,
                r**5/24+7*r**4/12+103*r**3/24+77*r**2/12+11*r/3,
                r**5/12+13*r**4/12+21*r**3/4+107*r**2/12+14*r/3,
                r**5/12+r**4+49*r**3/12+13*r**2/2+10*r/3,
                r**5/24+11*r**4/24+41*r**3/24+61*r**2/24+5*r/4,
                r**5/120+r**4/12+7*r**3/24+5*r**2/12+r/5]
    moments=rows=domination=cross=0
    for p in range(3,41):
        for _ in range(12):
            b=[Q(rng.randrange(-12,13),rng.randrange(1,8)) for j in range(p+1)]
            v=b
            for _ in range(5): v=prefix(v)
            J=sum(v)
            assert J==sum(comb(p+5-j,5)*b[j] for j in range(p+1))
            moments+=1
            b[0]=0
            E=envelope(p,b)
            M=sum(b); W=sum((p+1-j)*b[j] for j in range(p+1))
            V=sum(comb(p+1-j,2)*b[j] for j in range(p+1))
            K=sum(comb(p+3-j,3)*b[j] for j in range(p+1))
            # K is C(r+2,3), H is C(r+3,4), J is C(r+4,5).
            H=sum(comb(p+4-j,4)*b[j] for j in range(p+1))
            J=sum(comb(p+5-j,5)*b[j] for j in range(p+1))
            assert E==[J+H+15*K-17*V-10*W-M,5*J+4*H+11*K-6*V-5*W,10*J+6*H+5*K-V-W,10*J+4*H+K,5*J+H,J]
            assert E==[sum(weights(p+1-j)[i]*b[j] for j in range(1,p+1)) for i in range(6)]
            rows+=12
    for p in range(8,81):
        for k in range(1,p+1):
            for i,w in enumerate(weights(p+1-k),1):
                assert w<=d(p,k,p+i)
                domination+=1
    for a in range(65):
        u=Q(4*a,11*64)
        for b in range(65):
            c=Q(3,4)+Q(b,4*64)
            g=lambda x:x*(x-u)*(1+c*x)**4
            w=Q(1,128)
            assert g(-Q(1))<w<g(-Q(1,2))
            assert g(Q(0))<w<g(Q(1,2))
            cross+=4
    print(f'PASS: {moments} fifth moment checks; {rows} six-factor signed jet identities; {domination} general valence weight comparisons; {cross} exterior-root crossing comparisons')

def revision46_checks():
    from itertools import product
    gaps = sample_bounds = crossings = 0
    for r in range(8, 201):
        R = Q(r)
        W = R**5/120+R**4/8+73*R**3/24-R**2/8+79*R/20-1
        gap = 122*(R-8)**6+5190*(R-8)**5+89090*(R-8)**4+778410*(R-8)**3+3545348*(R-8)**2+7422960*(R-8)+4199040
        assert gap >= 0
        assert 1440*comb(2*r+1,6)-720*R*W == gap
        assert R*W <= 2*comb(2*r+1,6)
        gaps += 3
    for cs in product([Q(3,4)+Q(j,16) for j in range(5)], repeat=4):
        q = lambda x: prod(1+c*x for c in cs)
        assert q(-1) <= Q(1,256)
        assert q(Q(-1,2)) >= Q(1,16)
        assert q(Q(1,2)) >= 1
        sample_bounds += 3
        for j in range(17):
            u = Q(j,44)
            g = lambda x: x*(x-u)*q(x)
            w = Q(1,128)
            assert g(-1) < w
            assert w < g(Q(-1,2))
            assert g(0) < w
            assert w < g(Q(1,2))
            crossings += 4
    print(f"PASS: {gaps} exact six-factor gap checks; {sample_bounds} separated exterior sample bounds; {crossings} separated exterior crossing checks")



def revision47_checks():
    from random import Random
    rng = Random(47)
    def prefix(v):
        out=[]; acc=Q(0)
        for x in v:
            acc+=x; out.append(acc)
        return out
    def env(p,t,b):
        v=list(b)
        for _ in range(t-2): v=prefix(v)
        M=sum(v); W=sum((p+1-j)*v[j] for j in range(p+1))
        v=v+[W+M,W]+[Q(0)]*(t-2)
        for _ in range(t-2): v=[v[0]]+[v[j-1]+v[j] for j in range(1,len(v))]
        return v
    def weights(r):
        r=Q(r)
        return [r**5/120+r**4/8+73*r**3/24-r**2/8+79*r/20-1,
                r**5/24+7*r**4/12+103*r**3/24+77*r**2/12+11*r/3,
                r**5/12+13*r**4/12+21*r**3/4+107*r**2/12+14*r/3,
                r**5/12+r**4+49*r**3/12+13*r**2/2+10*r/3,
                r**5/24+11*r**4/24+41*r**3/24+61*r**2/24+5*r/4,
                r**5/120+r**4/12+7*r**3/24+5*r**2/12+r/5]
    split=finite=quadratic=cross=0
    for p in range(6,21):
        for _ in range(16):
            b=[Q(0)]+[Q(rng.randrange(-9,10),rng.randrange(1,8)) for j in range(p)]
            v=prefix(b); E6=env(p,6,v)+[Q(0)]; E7=env(p,7,b)
            for i in range(1,8):
                assert E7[p+i]==E6[p+i-1]+E6[p+i]; split+=1
            for i in range(1,7):
                assert E6[p+i]==sum(weights(p+1-k)[i-1]*v[k] for k in range(1,p+1)); split+=1
    for p in range(6,10):
        for k in range(1,p+1):
            for i in range(1,7):
                if p in (6,7) and k==1 and i==1: continue
                assert weights(p+1-k)[i-1]<=d(p,k,p+i); finite+=1
    pairs=[]
    for i in range(9):
        a=Q(31,32)+Q(i,256)
        for j in range(9):
            b=a*a+(1-a*a)*Q(j,8)
            assert 0<=1-2*a+b<=Q(1,16)
            assert Q(1,4)<=1-a+b/4
            assert 1<=1+a+b/4
            quadratic+=4; pairs.append((a,b))
    for a,b in pairs:
        for A,B in pairs:
            q=lambda x:(1+2*a*x+b*x*x)*(1+2*A*x+B*x*x)
            for u in (Q(0),Q(1,7),Q(4,11)):
                g=lambda x:x*(x-u)*q(x)
                assert g(-1)<Q(1,128)<g(Q(-1,2))
                assert g(0)<Q(1,128)<g(Q(1,2))
                cross+=4
    print(f"PASS: {split} seven-factor split and six-weight identities; {finite} finite six-factor comparisons; {quadratic} conjugate quadratic sample bounds; {cross} conjugate-sector crossing checks")

def revision48_checks():
    """Exact basis, uniform comparison and adaptive crossing regressions."""
    from random import Random
    rng=Random(48)
    def prefix(v):
        acc=Q(0); out=[]
        for x in v:
            acc+=x; out.append(acc)
        return out
    def env(p,t,b):
        v=list(b)
        for _ in range(t-2): v=prefix(v)
        M=sum(v); W=sum((p+1-j)*v[j] for j in range(p+1))
        v += [W+M,W]+[Q(0)]*(t-2)
        for _ in range(t-2): v=[v[0]]+[v[j-1]+v[j] for j in range(1,len(v))]
        return v
    def weights(r):
        r=Q(r)
        return (r**6/720+7*r**5/240+215*r**4/144+3*r**3/16+1081*r**2/180-103*r/60+1,
                r**6/120+r**5/6+53*r**4/24+6*r**3+527*r**2/60+23*r/6,
                r**6/48+19*r**5/48+157*r**4/48+167*r**3/16+341*r**2/24+20*r/3,
                r**6/36+r**5/2+31*r**4/9+21*r**3/2+505*r**2/36+13*r/2,
                r**6/48+17*r**5/48+107*r**4/48+307*r**3/48+33*r**2/4+15*r/4,
                r**6/120+2*r**5/15+19*r**4/24+13*r**3/6+27*r**2/10+6*r/5,
                r**6/720+r**5/48+17*r**4/144+5*r**3/16+137*r**2/360+r/6)
    finite=identity=uniform=gap=split=quadratic=cross=0
    for p,t in ((10,7),(11,7),(11,8)):
        for k in range(1,p+1):
            b=[Q(j==k) for j in range(p+1)]
            E=env(p,t,b)
            for i in range(1,t+1):
                assert E[p+i]<=d(p,k,p+i); finite+=1
        for _ in range(24):
            b=[Q(0)]+[Q(rng.randrange(-10,11),rng.randrange(1,10)) for j in range(p)]
            v=b
            for _ in range(t-6):v=prefix(v)
            E6=env(p,6,v)+[Q(0)]*(t-6); E=env(p,t,b)
            for i in range(1,t+1):
                assert E[p+i]==sum(comb(t-6,j)*E6[p+i-j] for j in range(t-5)); split+=1
    for p in range(4,35):
        for k in range(1,p+1):
            E=env(p,7,[Q(j==k) for j in range(p+1)])
            for i,w in enumerate(weights(p+1-k),1):
                assert E[p+i]==w; identity+=1
    for r in range(1,501):
        w=weights(r)
        for v in w[1:]:
            assert v<=20*w[0]; gap+=1
        if r>=10:
            assert r*w[0]<=2*comb(2*r+1,7); gap+=1
        else:
            assert r*w[0]<=2*(21-r)*comb(17,r-1); gap+=1
    for p in list(range(20,65))+[80,100,150]:
        for k in range(1,p+1):
            assert 20*d(p,k,p+1)<=d(p,k,p+2); uniform+=1
            for i,w in enumerate(weights(p+1-k),1):
                assert w<=d(p,k,p+i); uniform+=1
    pairs=[]
    for i in range(9):
        a=Q(15,16)+Q(i,128)
        for j in range(9):
            b=a*a+(1-a*a)*Q(j,8)
            assert 0<=1-2*a+b<=Q(1,8)
            assert Q(1,4)<=1-a+b/4
            assert 1<=1+a+b/4
            assert 1-2*a+b<=Q(2,5)*(1-a+b/4)
            quadratic+=5; pairs.append((a,b))
    for a,b in pairs:
        for A,B in pairs:
            q=lambda x:(1+2*a*x+b*x*x)*(1+2*A*x+B*x*x)
            assert q(-1)<=Q(1,64)
            assert 0<q(Q(-1,2))
            assert q(-1)<=Q(4,25)*q(Q(-1,2))
            assert 1<=q(Q(1,2)); cross+=4
            for u in (Q(0),Q(1,7),Q(4,11)):
                g=lambda x:x*(x-u)*q(x)
                lo=max(g(-1),g(0)); hi=min(g(Q(-1,2)),g(Q(1,2)))
                w=(lo+hi)/2
                assert g(-1)<w<g(Q(-1,2))
                assert g(0)<w<g(Q(1,2)); cross+=4
    total=finite+identity+uniform+gap+split+quadratic+cross
    print(f"PASS: {finite} finite eight/seven-factor weights; {split} split-envelope identities; {identity} seven-factor polynomial identities; {uniform} uniform comparisons; {gap} binomial/ratio gap checks; {quadratic} wider quadratic bounds; {cross} adaptive crossing checks (total {total})")
    return total

def revision49_checks():
    """Signed seven-factor jet identities and mixed-root exclusion samples."""
    from random import Random
    rng=Random(49)
    def prefix(v):
        acc=Q(0); out=[]
        for x in v:
            acc+=x; out.append(acc)
        return out
    def moment(v):
        return sum((len(v)-j)*x for j,x in enumerate(v))
    def weights(r):
        r=Q(r)
        M,W,V,K,H,J,L=1,r,r*(r-1)/2,prod(r+j for j in range(3))/6,prod(r+j for j in range(4))/24,prod(r+j for j in range(5))/120,prod(r+j for j in range(6))/720
        return (31*H+J-49*K+L+M+31*V+22*W,26*H+5*J-23*K+6*L+8*V+7*W,16*H+10*J-7*K+15*L+V+W,6*H+10*J-K+20*L,H+5*J+15*L,J+6*L,L)
    sixth=rows=linear=compare=mixed=real=0
    for p in range(4,41):
        for _ in range(16):
            b=[Q(rng.randrange(-12,13),rng.randrange(1,8)) for j in range(p+1)]
            v=b
            for j in range(5): v=prefix(v)
            L=moment(v)
            assert L==sum(comb(p+6-j,6)*b[j] for j in range(p+1)); sixth+=1
            M=sum(b); W=moment(b); V=sum(comb(p+1-j,2)*b[j] for j in range(p+1))
            E=v+[L+sum(v),L]+[Q(0)]*5
            for _ in range(5): E=[E[0]]+[E[j-1]+E[j] for j in range(1,len(E))]
            K,H,J=[sum(comb(p+k-j,k)*b[j] for j in range(p+1)) for k in (3,4,5)]
            target=(31*H+J-49*K+L+M+31*V+22*W,26*H+5*J-23*K+6*L+8*V+7*W,16*H+10*J-7*K+15*L+V+W,6*H+10*J-K+20*L,H+5*J+15*L,J+6*L,L)
            for i in range(7):
                assert E[p+i+1]==target[i]==sum(weights(p+1-j)[i]*b[j] for j in range(p+1)); rows+=2
    for p in list(range(20,51))+[64,80,100]:
        for k in range(1,p+1):
            for i,w in enumerate(weights(p+1-k),1):
                assert w<=d(p,k,p+i); compare+=1
    cs=[Q(2,3)+Q(i,36) for i in range(13)]
    for c in cs:
        assert 0<=1-c<=Q(1,3); assert Q(1,2)<=1-c/2; assert 1<=1+c/2
        assert 1-c<=Q(1,2)*(1-c/2); linear+=5
    def crossings(q):
        assert q(-1)<=Q(1,64) and q(Q(-1,2))>0
        assert q(-1)<=Q(4,25)*q(Q(-1,2)) and q(Q(1,2))>=1
        for u in (Q(0),Q(1,7),Q(1,4),Q(4,11)):
            g=lambda x:x*(x-u)*q(x)
            w=(max(g(-1),g(0))+min(g(Q(-1,2)),g(Q(1,2))))/2
            assert g(-1)<w<g(Q(-1,2)) and g(0)<w<g(Q(1,2))
        return 20
    for c in cs:
        for d0 in cs:
            for i in range(5):
                a=Q(15,16)+Q(i,64)
                for j in range(5):
                    b=a*a+(1-a*a)*Q(j,4)
                    mixed+=crossings(lambda x:(1+c*x)*(1+d0*x)*(1+2*a*x+b*x*x))
    from itertools import combinations_with_replacement
    for c in combinations_with_replacement(cs,4):
        real+=crossings(lambda x:prod(1+t*x for t in c))
    total=sixth+rows+linear+compare+mixed+real
    print(f"PASS: {sixth} sixth moment identities; {rows} signed seven-factor row comparisons; {compare} uniform weight comparisons; {linear} linear sample bounds; {mixed} mixed-root crossing comparisons; {real} wider real-root crossing comparisons (total {total})")
    return total

def revision50_checks():
    """Bounded seven-weight certificates and asymmetric conjugate-pair crossings."""
    def weights(r):
        r=Q(r)
        M,W,V,K,H,J,L=1,r,r*(r-1)/2,prod(r+j for j in range(3))/6,prod(r+j for j in range(4))/24,prod(r+j for j in range(5))/120,prod(r+j for j in range(6))/720
        return (L+J+31*H-49*K+31*V+22*W+M,6*L+5*J+26*H-23*K+8*V+7*W,15*L+10*J+16*H-7*K+V+W,20*L+10*J+6*H-K,15*L+5*J+H,6*L+J,L)
    certs=[([35280,86916,83926,34650,9670,114,4],[]),([25200,63540,64060,26565,4145],[(5,5),(200,4)]),([25200,62880,62480,20800],[(10,5),(400,4),(230,3)]),([35280,86100,81880,32775,5615],[(5,5),(170,4)]),([45360,110052,102946,41730,10810,138,4],[]),([49680,120516,112416,45915,11775,249,9],[])]
    bounded=medium=small=quadratic=crossing=0
    for j in range(381):
        r=1+Q(j,20); x=r-1; w=weights(r)
        for i,(a,terms) in enumerate(certs,1):
            cert=sum(c*x**n for n,c in enumerate(a))+sum(c*(20-r)*x**n for c,n in terms)
            assert cert==720*(10*w[0]-w[i]) and cert>=0
            bounded+=2
    for r in range(1,10):
        assert r*weights(r)[0] <= 2*(13-r)*comb(17,r-1); small+=1
    for p in list(range(9,51))+[64,80,100]:
        for k in range(1,p+1):
            for i,w in enumerate(weights(p+1-k),1):
                assert w<=d(p,k,p+i); medium+=1
    sectors=[]
    for lo,cap,ratio in [(Q(7,8),Q(1,4),Q(2,3)),(Q(31,32),Q(1,16),Q(2,9))]:
        pairs=[]
        for j in range(13):
            a=lo+(1-lo)*Q(j,12)
            for k in range(7):
                b=a*a+(1-a*a)*Q(k,6)
                assert 0<=1-2*a+b<=cap and 1-a+b/4>=Q(1,4) and 1+a+b/4>=1
                assert 1-2*a+b<=ratio*(1-a+b/4); quadratic+=5
                pairs.append((a,b))
        sectors.append(pairs)
    for a,b in sectors[0]:
        for A,B in sectors[1]:
            def q(x): return (1+2*a*x+b*x*x)*(1+2*A*x+B*x*x)
            assert q(-1)<=Q(1,64) and q(Q(-1,2))>0 and q(Q(1,2))>=1
            assert q(-1)<=Q(4,27)*q(Q(-1,2)); crossing+=4
            for u in (Q(0),Q(1,7),Q(1,4),Q(4,11)):
                g=lambda x:x*(x-u)*q(x)
                w=(max(g(-1),g(0))+min(g(Q(-1,2)),g(Q(1,2))))/2
                assert g(-1)<w<g(Q(-1,2)) and g(0)<w<g(Q(1,2)); crossing+=4
    total=bounded+medium+small+quadratic+crossing
    print(f"PASS: {bounded} bounded polynomial certificate checks; {small} small-index binomial gaps; {medium} seven-factor weight comparisons; {quadratic} asymmetric quadratic bounds; {crossing} asymmetric crossing comparisons (total {total})")
    return total

def revision51_checks():
    """Independent signed eight-factor envelopes, weight certificates and late crossings."""
    from random import Random
    from itertools import combinations_with_replacement
    rng=Random(51)
    def prefix(v):
        acc=Q(0); out=[]
        for x in v: acc+=x; out.append(acc)
        return out
    def row(M,W,V,K,H,J,L,T):
        return (T+L+63*J-129*H+111*K-49*V-38*W-M,7*T+6*L+57*J-72*H+39*K-10*V-9*W,21*T+15*L+42*J-30*H+9*K-V-W,35*T+20*L+22*J-8*H+K,35*T+15*L+7*J-H,21*T+6*L+J,7*T+L,T)
    def weights(r):
        r=Q(r)
        return row(1,r,r*(r-1)/2,*(prod(r+j for j in range(k))/F(k) for k in range(3,8)))
    moments=rows=compare=gap=ratios=cross=0
    for p in range(5,41):
        for _ in range(16):
            b=[Q(rng.randrange(-12,13),rng.randrange(1,8)) for j in range(p+1)]
            v=b
            for _ in range(6): v=prefix(v)
            T=sum((p+1-j)*x for j,x in enumerate(v))
            assert T==sum(comb(p+7-j,7)*x for j,x in enumerate(b)); moments+=1
            E=v+[T+sum(v),T]+[Q(0)]*6
            for _ in range(6): E=[E[0]]+[E[j-1]+E[j] for j in range(1,len(E))]
            vals=row(sum(b),sum((p+1-j)*x for j,x in enumerate(b)),sum(comb(p+1-j,2)*x for j,x in enumerate(b)),*(sum(comb(p+k-j,k)*x for j,x in enumerate(b)) for k in range(3,8)))
            for i in range(8):
                assert E[p+i+1]==vals[i]==sum(weights(p+1-j)[i]*x for j,x in enumerate(b)); rows+=2
    for r in range(1,12):
        assert r*weights(r)[0]<=2*(13-r)*comb(25,r-1); gap+=1
    for r in range(12,201):
        assert r*weights(r)[0]<=2*comb(2*r+1,8); gap+=1
    for p in list(range(11,71))+[80,100,128]:
        c=12 if p<20 else 20 if p<35 else 35
        for k in range(1,p+1):
            w=weights(p+1-k)
            for i,x in enumerate(w,1):
                assert x<=d(p,k,p+i); compare+=1
            if p>=12:
                assert c*d(p,k,p+1)<=d(p,k,p+2); ratios+=1
                for x in w[1:]: assert x<=c*w[0]; ratios+=1
    for c,upper in ((12,19),(20,34),(35,100)):
        for j in range(4*(upper-1)+1):
            w=weights(1+Q(j,4))
            for x in w[1:]: assert x<=c*w[0]; ratios+=1
    cs=[Q(3,5)+Q(j,30) for j in range(13)]
    def crossing(q):
        assert q(-1)<=Q(1,16) and q(Q(-1,2))>0 and q(-1)<=q(Q(-1,2))/5 and q(Q(5,6))>=1
        for u in (Q(0),Q(1,7),Q(1,4),Q(4,11),Q(1,2),Q(2,3)):
            g=lambda x:x*(x-u)*q(x)
            w=(max(g(-1),g(0))+min(g(Q(-1,2)),g(Q(5,6))))/2
            assert g(-1)<w<g(Q(-1,2)) and g(0)<w<g(Q(5,6))
        return 28
    for c in combinations_with_replacement(cs,4):
        cross+=crossing(lambda x:prod(1+t*x for t in c))
    for c in cs:
        for d0 in cs:
            for j in range(5):
                a=Q(15,16)+Q(j,64)
                for l in range(5):
                    b=a*a+(1-a*a)*Q(l,4)
                    cross+=crossing(lambda x:(1+c*x)*(1+d0*x)*(1+2*a*x+b*x*x))
    total=moments+rows+compare+gap+ratios+cross
    print(f"PASS: {moments} seventh moment identities; {rows} signed eight-factor rows; {compare} uniform weight comparisons; {gap} first-row gaps; {ratios} tail-ratio comparisons; {cross} late crossing checks (total {total})")
    return total

def revision52_checks():
    """Independent ninth-factor identities, weight domination and complex phase disks."""
    from random import Random
    rng=Random(52)
    def prefix(v):
        acc=Q(0); out=[]
        for x in v: acc+=x; out.append(acc)
        return out
    def rows(M,W,V,K,H,J,L,T,U):
        return (351*H-321*J-209*K+127*L+M+T+U+71*V+58*W,150*H-201*J-59*K+120*L+7*T+8*U+12*V+11*W,48*H-102*J-11*K+99*L+21*T+28*U+V+W,10*H-38*J-K+64*L+35*T+56*U,H-9*J+29*L+35*T+70*U,-J+8*L+21*T+56*U,L+7*T+28*U,T+8*U,U)
    def weights(r):
        r=Q(r)
        return rows(1,r,r*(r-1)/2,*(prod(r+j for j in range(k))/F(k) for k in range(3,9)))
    moment=identity=compare=gap=ratio=phase=phasehits=0
    for p in range(6,42):
        for _ in range(12):
            b=[Q(rng.randrange(-12,13),rng.randrange(1,8)) for j in range(p+1)]
            v=b
            for _ in range(7): v=prefix(v)
            U=sum((p+1-j)*x for j,x in enumerate(v))
            assert U==sum(comb(p+8-j,8)*x for j,x in enumerate(b)); moment+=1
            E=v+[U+sum(v),U]+[Q(0)]*7
            for _ in range(7): E=[E[0]]+[E[j-1]+E[j] for j in range(1,len(E))]
            rs=rows(sum(b),sum((p+1-j)*x for j,x in enumerate(b)),sum(comb(p+1-j,2)*x for j,x in enumerate(b)),*(sum(comb(p+k-j,k)*x for j,x in enumerate(b)) for k in range(3,9)))
            for i in range(9):
                assert E[p+i+1]==rs[i]==sum(weights(p+1-j)[i]*x for j,x in enumerate(b)); identity+=2
    for r in range(1,15):
        assert r*weights(r)[0]<=2*(16-r)*comb(31,r-1); gap+=1
    for r in range(15,241):
        assert r*weights(r)[0]<=2*comb(2*r+1,9); gap+=1
    for p in list(range(12,81))+[100,128]:
        C=15 if p<20 else 20 if p<35 else 35 if p<70 else 70
        for k in range(1,p+1):
            w=weights(p+1-k)
            for i,x in enumerate(w,1):
                assert x<=d(p,k,p+i); compare+=1
            if p>=15:
                assert C*d(p,k,p+1)<=d(p,k,p+2); ratio+=1
                for x in w[1:]: assert x<=C*w[0]; ratio+=1
    for C,upper in ((15,19),(20,34),(35,69),(70,150)):
        for j in range(4*(upper-1)+1):
            w=weights(1+Q(j,4))
            for x in w[1:]: assert x<=C*w[0]; ratio+=1
    for r in (Q(1,6),Q(1,5),Q(1,4),Q(2,7),Q(1,3),Q(7,20),Q(4,11)):
        for ix in range(81):
            x=Q(ix,50)
            for iy in range(-20,21):
                y=Q(iy,50); z2=x*x+y*y; dist2=(1-x)**2+y*y
                assert dist2==1-2*x+z2; phase+=1
                cap=1-Q(11,4)*r
                if cap>0 and z2>(Q(7,2)*r)**2 and dist2<cap**2:
                    assert x>Q(11,4)*r+Q(75,32)*r*r
                    assert x>Q(691,224)*r and abs(y)<cap
                    phasehits+=1; phase+=3
    assert phasehits>0
    total=moment+identity+compare+gap+ratio+phase
    print(f"PASS: {moment} eighth moment identities; {identity} signed nine-factor rows; {compare} uniform weight comparisons; {gap} first-row gaps; {ratio} tail-ratio comparisons; {phase} complex phase checks ({phasehits} nonvacuous phase samples; total {total})")
    return total

def revision53_checks():
    """Finite tail dominance, exact deficit identities, and general complex phase implication."""
    from random import Random
    rng=Random(53)
    def w8(R):
        R=Q(R)
        return (R**7/5040+R**6/180+209*R**5/360+5*R**4/36+3787*R**3/720-103*R**2/90+1747*R/420-1,
                R**7/720+3*R**6/80+607*R**5/720+167*R**4/48+833*R**3/90+599*R**2/60+22*R/5,
                R**7/240+13*R**6/120+167*R**5/120+85*R**4/12+4249*R**3/240+2497*R**2/120+89*R/10,
                R**7/144+25*R**6/144+1307*R**5/720+1291*R**4/144+199*R**3/9+931*R**2/36+166*R/15,
                R**7/144+R**6/6+571*R**5/360+89*R**4/12+2557*R**3/144+245*R**2/12+173*R/20,
                R**7/240+23*R**6/240+69*R**5/80+185*R**4/48+134*R**3/15+201*R**2/20+21*R/5,
                R**7/720+11*R**6/360+19*R**5/72+41*R**4/36+1849*R**3/720+1019*R**2/360+7*R/6,
                R**7/5040+R**6/240+5*R**5/144+7*R**4/48+29*R**3/90+7*R**2/20+R/7)
    def w9(R):
        R=Q(R)
        return (R**8/40320+R**7/1120+181*R**6/960+13*R**5/240+6109*R**4/1920-179*R**3/480+71867*R**2/10080-611*R/280+1,
                R**8/5040+R**7/144+187*R**6/720+1049*R**5/720+2171*R**4/360+821*R**3/72+1282*R**2/105+139*R/30,
                R**8/1440+17*R**7/720+323*R**6/720+1189*R**5/360+18649*R**4/1440+19613*R**3/720+143*R**2/5+343*R/30,
                R**8/720+11*R**7/240+491*R**6/720+1189*R**5/240+869*R**4/45+1223*R**3/30+7741*R**2/180+517*R/30,
                R**8/576+R**7/18+1073*R**6/1440+1853*R**5/360+11273*R**4/576+2935*R**3/72+30731*R**2/720+511*R/30,
                R**8/720+31*R**7/720+131*R**6/240+2599*R**5/720+533*R**4/40+9797*R**3/360+5063*R**2/180+167*R/15,
                R**8/1440+R**7/48+61*R**6/240+13*R**5/8+2803*R**4/480+187*R**3/16+2143*R**2/180+14*R/3,
                R**8/5040+29*R**7/5040+49*R**6/720+61*R**5/144+67*R**4/45+527*R**3/180+103*R**2/35+8*R/7,
                R**8/40320+R**7/1440+23*R**6/2880+7*R**5/144+967*R**4/5760+469*R**3/1440+363*R**2/1120+R/8)
    tail=balance=phase=hits=0
    for m,low,high,w in ((8,8,12,w8),(9,10,12,w9)):
        for p in range(low,high):
            for k in range(1,p+1):
                ws=w(p+1-k)
                for i in range(2,m+1):
                    assert ws[i-1]<=d(p,k,p+i); tail+=1
    deficits_8_8=(19255, 5612, -60, -1156, -710, -244, -53, -8)
    deficits_8_9=(26076, -1077, -10572, -9376, -5100, -1917, -498, -86, -10)
    deficits_8_10=(13384, -47568, -63093, -49332, -27787, -11712, -3665, -820, -123, -12)
    deficits_9_10=(178718, 39458, -20440, -30199, -20118, -9059, -2914, -661, -102, -11)
    deficits_9_11=(204368, -89372, -196978, -178387, -112393, -53501, -19489, -5343, -1059, -143, -13)
    for m,p,w,deficits in ((8,8,w8,deficits_8_8),(8,9,w8,deficits_8_9),(8,10,w8,deficits_8_10),(9,10,w9,deficits_9_10),(9,11,w9,deficits_9_11)):
        assert tuple(w(p+1-k)[0]-d(p,k,p+1) for k in range(1,p+1))==deficits
        balance+=p
        for _ in range(600):
            b=[Q(rng.randrange(21),rng.randrange(1,10)) for k in range(p)]
            E=sum(w(p-k)[0]*b[k] for k in range(p))
            G=sum(d(p,k+1,p+1)*b[k] for k in range(p))
            delta=sum(a*x for a,x in zip(deficits,b))
            assert E-G==delta and (E>G)==(delta>0); balance+=2
    for ir in range(1,41):
        r=Q(ir,60); cap=1-Q(3,2)*r
        for ix in range(0,81):
            x=Q(ix,40)
            for iy in range(-20,21):
                y=Q(iy,40); z2=x*x+y*y; dist2=(1-x)**2+y*y
                if cap>0 and 6*r*r<z2 and dist2<cap*cap:
                    assert r<Q(2,3) and x>Q(3,2)*r+Q(15,8)*r*r and abs(y)<cap
                    hits+=1; phase+=3
                phase+=1
    assert hits>0
    total=tail+balance+phase
    print(f"PASS: {tail} finite tail weights; {balance} exact deficit checks; {phase} complex phase checks ({hits} nonvacuous samples; total {total})")
    return total

def revision54_checks():
    """Lower-valence tail weights and fourth-row angular cone certificate."""
    weights=cone=hits=cert=0
    for m,lo,hi,offset in ((7,7,12,2),(8,7,8,3),(9,8,10,3)):
        for p in range(lo,hi):
            for k in range(1,p+1):
                v=[int(j==k) for j in range(p+1)]
                for _ in range(m-2): v=[sum(v[:j+1]) for j in range(p+1)]
                U=sum((p+1-j)*x for j,x in enumerate(v))
                a=v+[U+sum(v),U]+[0]*(m-2)
                for _ in range(m-2): a=[a[0]]+[a[j-1]+a[j] for j in range(1,len(a))]
                for i in range(offset,m+1):
                    assert a[p+i]<=d(p,k,p+i); weights+=1
    for j in range(1,100):
        r=Q(1,7)+(Q(4,11)-Q(1,7))*Q(j,100)
        cap=1-Q(11,4)*r
        for i in range(101):
            s=4*r*Q(i,100)
            g=s*s-Q(5,3)*s+Q(11,2)*r-Q(121,16)*r*r
            assert g>=0; cert+=1
            if r<=Q(1,6):
                assert g==(4*r-s)*(Q(5,3)-s-4*r)+r*(Q(135,16)*r-Q(7,6))
            else:
                assert g==(s-Q(5,6))**2+(r-Q(1,6))*(Q(11,2)-Q(121,16)*(r+Q(1,6)))+Q(7,576)
            cert+=1
        for ix in range(10,76):
            x=Q(ix,50)
            for iy in range(-12,13):
                y=Q(iy,50); n2=x*x+y*y
                if n2<=16*r*r and (1-x)**2+y*y<cap*cap:
                    assert x>0 and 36*x*x>25*n2; hits+=1
                cone+=1
    assert hits>0
    total=weights+cert+cone
    print(f'PASS: {weights} lower-valence weights; {cert} cone certificate checks; {cone} complex cone samples ({hits} nonvacuous; total {total})')
    return total

def revision55_checks():
    """Exact boundary tail, sparse input and phase-radius comparisons."""
    weights=sparse=phase=hits4=hitsall=0
    def envelope(p,k,m):
        v=[int(j==k) for j in range(p+1)]
        for _ in range(m-2): v=[sum(v[:j+1]) for j in range(p+1)]
        U=sum((p+1-j)*x for j,x in enumerate(v))
        a=v+[U+sum(v),U]+[0]*(m-2)
        for _ in range(m-2): a=[a[0]]+[a[j-1]+a[j] for j in range(1,len(a))]
        return a
    for m,p,off in ((7,6,3),(8,6,4),(9,7,4),(9,6,5)):
        for k in range(1,p+1):
            a=envelope(p,k,m)
            for i in range(off,m+1):
                assert a[p+i]<=d(p,k,p+i); weights+=1
    for m,p in ((7,7),(7,8),(8,8),(9,10)):
        for k in range(3,p+1):
            a=envelope(p,k,m)
            for i in range(1,m+1):
                assert a[p+i]<=d(p,k,p+i); sparse+=1
    for j in range(1,67):
        r=Q(j,100)
        for ix in range(1,81):
            x=Q(ix,50)
            for iy in range(-10,11):
                y=Q(iy,50); m=x*x+y*y; dist=(1-x)**2+y*y
                if 1-Q(11,4)*r>0 and m>Q(49,4)*r*r and dist<(1-Q(11,4)*r)**2:
                    assert r<Q(8,25); hits4+=1
                if 1-Q(3,2)*r>0 and m>6*r*r and dist<(1-Q(3,2)*r)**2:
                    assert r<Q(36,71); hitsall+=1
                phase+=1
    assert hits4>0 and hitsall>0
    total=weights+sparse+phase
    print(f'PASS: {weights} deep-tail weights; {sparse} sparse weights; {phase} phase-radius samples ({hits4} fourth, {hitsall} either-row nonvacuous; total {total})')
    return total

def revision56_checks():
    """Exact sparse-input envelope comparisons and collective real-factor certificates."""
    weights=pair=triple=real=mixed=0
    def envelope(p,k,m):
        v=[int(j==k) for j in range(p+1)]
        for _ in range(m-2): v=[sum(v[:j+1]) for j in range(p+1)]
        U=sum((p+1-j)*x for j,x in enumerate(v))
        a=v+[U+sum(v),U]+[0]*(m-2)
        for _ in range(m-2): a=[a[0]]+[a[j-1]+a[j] for j in range(1,len(a))]
        return a
    for m,lo,hi,cut in ((7,6,7,4),(8,6,8,6),(8,7,8,5),(9,6,10,6),(9,9,10,4)):
        for p in range(lo,hi):
            for k in range(cut,p+1):
                a=envelope(p,k,m)
                for i in range(1,m+1):
                    assert a[p+i]<=d(p,k,p+i); weights+=1
    for i in range(51):
        x=Q(i,100)
        for j in range(51-i):
            y=Q(j,100)
            assert x*y<=Q(1,16); pair+=1
            for k in range(51-i-j):
                t=Q(k,100)
                assert x*y*t<=Q(1,216); triple+=1
    for i in range(11):
        for j in range(11-i):
            for k in range(11-i-j):
                for l in range(11-i-j-k):
                    cs=[1-Q(t,20) for t in (i,j,k,l)]
                    q=lambda x: prod(1+c*x for c in cs)
                    neg,half,pos=(q(x) for x in (-1,Q(-1,2),Q(5,6)))
                    assert neg<=Q(1,256) and half>=Q(1,16) and pos>=1
                    for u in (Q(0),Q(1,7),Q(1,4),Q(8,25),Q(36,71),Q(2,3)):
                        g0=(1+u)*neg; g1=Q(1,2)*(Q(1,2)+u)*half; g2=Q(5,6)*(Q(5,6)-u)*pos
                        assert max(g0,0)<min(g1,g2); real+=1
    for i in range(11):
        for j in range(11-i):
            for k in range(11-i-j):
                c=1-Q(i,20); e=1-Q(j,20); a=1-Q(k,40)
                for t in range(11):
                    b=a*a+(1-a*a)*Q(t,10)
                    q=lambda x: (1+c*x)*(1+e*x)*(1+2*a*x+b*x*x)
                    neg,half,pos=(q(x) for x in (-1,Q(-1,2),Q(5,6)))
                    assert neg<=Q(1,216) and half>=Q(1,16) and pos>=1
                    for u in (Q(0),Q(1,7),Q(1,4),Q(8,25),Q(36,71),Q(2,3)):
                        g0=(1+u)*neg; g1=Q(1,2)*(Q(1,2)+u)*half; g2=Q(5,6)*(Q(5,6)-u)*pos
                        assert max(g0,0)<min(g1,g2); mixed+=1
    total=weights+pair+triple+real+mixed
    print(f'PASS: {weights} sparse envelope weights; {pair} pair-deficit and {triple} triple-deficit bounds; {real} collective real crossings; {mixed} collective mixed crossings (total {total})')
    return total

def revision57_checks():
    """Two-row deficit identities and collective exterior factor estimates."""
    weights=balances=real=conjugate=0
    def envelope(p,k,m):
        v=[int(j==k) for j in range(p+1)]
        for _ in range(m-2): v=[sum(v[:j+1]) for j in range(p+1)]
        U=sum((p+1-j)*x for j,x in enumerate(v))
        a=v+[U+sum(v),U]+[0]*(m-2)
        for _ in range(m-2): a=[a[0]]+[a[j-1]+a[j] for j in range(1,len(a))]
        return a
    for p,m,deficits in [(6,7,[[2045, 640, 91, -24, -17, -5], [1606, -2986, -3058, -1524, -428, -57]])]:
        for i in range(1,m+1):
            ws=[envelope(p,k,m)[p+i] for k in range(1,p+1)]
            ds=[d(p,k,p+i) for k in range(1,p+1)]
            if i<=2:
                assert [w-t for w,t in zip(ws,ds)]==deficits[i-1]
                for t in range(128):
                    b=[Q((t*(k+3)+k*k)%29,11) for k in range(1,p+1)]
                    assert sum((w-v)*z for w,v,z in zip(ws,ds,b))==sum(c*z for c,z in zip(deficits[i-1],b)); balances+=1
            else:
                assert all(w<=v for w,v in zip(ws,ds))
            weights+=p
    for p,m,deficits in [(7,8,[[11254, 4126, 1014, 80, -50, -24, -6], [13755, -9372, -13088, -8052, -3030, -688, -77]])]:
        for i in range(1,m+1):
            ws=[envelope(p,k,m)[p+i] for k in range(1,p+1)]
            ds=[d(p,k,p+i) for k in range(1,p+1)]
            if i<=2:
                assert [w-t for w,t in zip(ws,ds)]==deficits[i-1]
                for t in range(128):
                    b=[Q((t*(k+3)+k*k)%29,11) for k in range(1,p+1)]
                    assert sum((w-v)*z for w,v,z in zip(ws,ds,b))==sum(c*z for c,z in zip(deficits[i-1],b)); balances+=1
            else:
                assert all(w<=v for w,v in zip(ws,ds))
            weights+=p
    for p,m,deficits in [(8,9,[[61908, 24745, 7609, 1497, 41, -85, -32, -7], [94356, -21175, -51658, -38286, -17678, -5405, -1034, -100]])]:
        for i in range(1,m+1):
            ws=[envelope(p,k,m)[p+i] for k in range(1,p+1)]
            ds=[d(p,k,p+i) for k in range(1,p+1)]
            if i<=2:
                assert [w-t for w,t in zip(ws,ds)]==deficits[i-1]
                for t in range(128):
                    b=[Q((t*(k+3)+k*k)%29,11) for k in range(1,p+1)]
                    assert sum((w-v)*z for w,v,z in zip(ws,ds,b))==sum(c*z for c,z in zip(deficits[i-1],b)); balances+=1
            else:
                assert all(w<=v for w,v in zip(ws,ds))
            weights+=p
    for p,m,deficits in [(9,9,[[113102, 41576, 8561, -1707, -2447, -1166, -339, -65, -9], [37590, -248364, -296983, -211594, -106371, -38606, -9825, -1610, -135]])]:
        for i in range(1,m+1):
            ws=[envelope(p,k,m)[p+i] for k in range(1,p+1)]
            ds=[d(p,k,p+i) for k in range(1,p+1)]
            if i<=2:
                assert [w-t for w,t in zip(ws,ds)]==deficits[i-1]
                for t in range(128):
                    b=[Q((t*(k+3)+k*k)%29,11) for k in range(1,p+1)]
                    assert sum((w-v)*z for w,v,z in zip(ws,ds,b))==sum(c*z for c,z in zip(deficits[i-1],b)); balances+=1
            else:
                assert all(w<=v for w,v in zip(ws,ds))
            weights+=p
    for i in range(21):
        for j in range(21-i):
            for k in range(21-i-j):
                for l in range(21-i-j-k):
                    cs=[1-Q(t,20) for t in (i,j,k,l)]
                    q=lambda x: prod(1+c*x for c in cs)
                    neg,half,pos=(q(x) for x in (-1,Q(-1,2),Q(5,6)))
                    assert neg<=Q(1,256) and half>=Q(1,16) and pos>=1
                    for u in (Q(0),Q(1,7),Q(8,25),Q(2,3)):
                        assert max(0,(1+u)*neg)<min(Q(1,2)*(Q(1,2)+u)*half,Q(5,6)*(Q(5,6)-u)*pos); real+=1
    for i in range(11):
        for j in range(11-i):
            a=1-Q(i,100); A=1-Q(j,100)
            for k in range(11):
                b=a*a+(1-a*a)*Q(k,10)
                for l in range(11):
                    B=A*A+(1-A*A)*Q(l,10)
                    q=lambda x: (1+2*a*x+b*x*x)*(1+2*A*x+B*x*x)
                    neg,half,pos=(q(x) for x in (-1,Q(-1,2),Q(5,6)))
                    assert neg<=Q(1,100) and half>=Q(1,16) and pos>=1
                    for u in (Q(0),Q(1,7),Q(8,25),Q(2,3)):
                        assert max(0,(1+u)*neg)<min(Q(1,2)*(Q(1,2)+u)*half,Q(5,6)*(Q(5,6)-u)*pos); conjugate+=1
    total=weights+balances+real+conjugate
    print(f'PASS: {weights} finite weights; {balances} deficit identities; {real} real crossings; {conjugate} conjugate crossings (total {total})')
    return total

def revision58_checks():
    """Exact low-valence envelope comparisons and conjugate ratio certificates."""
    weights=ratios=crossings=0
    def envelope(p,k,m):
        v=[int(j==k) for j in range(p+1)]
        for _ in range(m-2): v=[sum(v[:j+1]) for j in range(p+1)]
        U=sum((p+1-j)*x for j,x in enumerate(v))
        a=v+[U+sum(v),U]+[0]*(m-2)
        for _ in range(m-2): a=[a[0]]+[a[j-1]+a[j] for j in range(1,len(a))]
        return a
    for p,m,k0,i0 in [(3,6,1,4),(4,6,1,3),(5,6,1,3),(4,7,1,4),(5,7,1,3),(5,8,1,4),
                        (3,6,3,1),(4,6,4,1),(5,6,3,1),(4,7,4,1),(5,7,5,1),(5,8,5,1)]:
        for k in range(k0,p+1):
            for i in range(i0,m+1):
                assert envelope(p,k,m)[p+i]<=d(p,k,p+i); weights+=1
    for i in range(15):
        for j in range(15-i):
            x,y=Q(i,100),Q(j,100)
            rx,ry=2*x/(Q(1,4)+x),2*y/(Q(1,4)+y)
            assert rx*ry<=Q(1,5); ratios+=1
            a,A=1-x,1-y
            for k in range(11):
                b=a*a+(1-a*a)*Q(k,10)
                for l in range(11):
                    B=A*A+(1-A*A)*Q(l,10)
                    assert 1-2*a+b<=rx*(1-a+b/4)
                    assert 1-2*A+B<=ry*(1-A+B/4); ratios+=2
                    q=lambda t:(1+2*a*t+b*t*t)*(1+2*A*t+B*t*t)
                    neg,half,pos=(q(t) for t in (-1,Q(-1,2),Q(5,6)))
                    assert neg<=Q(1,16) and half>0 and neg<=half/5 and pos>=1
                    for u in (Q(0),Q(1,7),Q(8,25),Q(2,3)):
                        assert max(0,(1+u)*neg)<min(Q(1,2)*(Q(1,2)+u)*half,Q(5,6)*(Q(5,6)-u)*pos); crossings+=1
    total=weights+ratios+crossings
    print(f'PASS: {weights} low-valence envelope weights; {ratios} conjugate ratio checks; {crossings} crossing samples (total {total})')
    return total

def revision59_checks():
    from itertools import product
    from math import gcd, lcm
    cases=[(3,6,4),(4,6,3),(5,6,3),(4,7,4),(5,7,3),(5,8,4)]
    def envelope(p,k,m):
        v=[int(j==k) for j in range(p+1)]
        for _ in range(m-2): v=[sum(v[:j+1]) for j in range(p+1)]
        U=sum((p+1-j)*x for j,x in enumerate(v))
        a=v+[U+sum(v),U]+[0]*(m-2)
        for _ in range(m-2): a=[a[0]]+[a[j-1]+a[j] for j in range(1,len(a))]
        return a
    # Integer vectors are exactly the signed envelope minus Goodman deficits
    # written in the Lean theorems (positive entries on the left).
    vectors=[(90,19,0),(86,7,-3),(64,-41,-18),
             (103,28,3,-1),(296,-73,-82,-21),
             (368,83,-6,-11,-4),(55,-824,-649,-242,-40),
             (478,136,21,-1),(1022,163,-28,-15),(1095,-426,-374,-85),
             (1080,355,74,4,-3),(1865,-98,-413,-188,-34),
             (2520,825,190,22,-2),(5777,1292,-21,-112,-27),(3926,-806,-1260,-511,-82)]
    weights=balances=geometry=nonvacuous=0
    idx=0
    for p,m,start in cases:
        for i in range(1,start):
            diff=[Q(envelope(p,k,m)[p+i])-d(p,k,p+i) for k in range(1,p+1)]
            den=lcm(*(v.denominator for v in diff))
            raw=[int(x*den) for x in diff]; g=gcd(*raw)
            assert tuple(x//g for x in raw)==vectors[idx]; weights+=p
            for a in product(range(4),repeat=p):
                sd=sum(x*y for x,y in zip(diff,a)); sv=sum(x*y for x,y in zip(vectors[idx],a))
                assert sd==Q(g,den)*sv
                assert (sd<=0)==(sv<=0); balances+=1
            idx+=1
    # Rational Gaussian points: compare squared moduli, without floating point.
    pts=[(Q(x,4),Q(y,4)) for x in range(-4,5) for y in range(-4,5) if x*x+y*y<=16]
    # Use a deterministic subset for the four-point sweep; include dense aligned sector.
    pts=[z for z in pts if z[0]>=0 or z[1]==0]
    def sq(z): return z[0]*z[0]+z[1]*z[1]
    def sub(a,b): return (a[0]-b[0],a[1]-b[1])
    # Ordered points are unnecessary: both certificates are symmetric.
    from itertools import combinations_with_replacement
    for v in combinations_with_replacement(pts,4):
        s=(sum(z[0] for z in v),sum(z[1] for z in v))
        dispersion=sum(sq(sub(v[i],v[j])) for i in range(4) for j in range(i+1,4))
        assert dispersion==4*sum(sq(z) for z in v)-sq(s); geometry+=1
        if sq(s)>Q(49,4):
            assert all(sq(z)>Q(1,4) for z in v)
            assert dispersion<Q(15,4); nonvacuous+=1
    total=weights+balances+geometry
    print(f'PASS: {weights} signed deficit weights; {balances} exact balance checks; {geometry} reciprocal dispersion checks ({nonvacuous} nonvacuous; total {total})')
    return total

def revision60_checks():
    from itertools import product, combinations_with_replacement
    # Each later deficit vector is dominated by a nonnegative multiple of the first.
    cases=[[(103,28,3,-1),(296,-73,-82,-21)],
           [(368,83,-6,-11,-4),(55,-824,-649,-242,-40)],
           [(478,136,21,-1),(1022,163,-28,-15),(1095,-426,-374,-85)],
           [(1080,355,74,4,-3),(1865,-98,-413,-188,-34)],
           [(2520,825,190,22,-2),(5777,1292,-21,-112,-27),(3926,-806,-1260,-511,-82)]]
    certs=balances=active=0
    for rows in cases:
        first=rows[0]
        for row in rows[1:]:
            lam=max([Q(v,u) for u,v in zip(first,row) if u>0]+[Q(0)])
            assert all(v<=lam*u for u,v in zip(first,row)); certs+=len(row)
        for a in product(range(5),repeat=len(first)):
            if sum(x*y for x,y in zip(first,a))<=0:
                assert all(sum(x*y for x,y in zip(row,a))<=0 for row in rows[1:]);active+=1
            balances+=1
    unit=0
    for v in product([Q(k,12) for k in range(13)],repeat=4):
        assert prod(v)>=sum(v)-3;unit+=1
    pts=[(Q(x,5),Q(y,5)) for x in range(0,6) for y in range(-5,6) if x*x+y*y<=25]
    def add(a,b): return (a[0]+b[0],a[1]+b[1])
    def sub(a,b): return (a[0]-b[0],a[1]-b[1])
    def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(z): return z[0]**2+z[1]**2
    geo=nonvac=0
    from itertools import combinations
    for v in combinations_with_replacement(pts,4):
        s=(sum(z[0] for z in v),sum(z[1] for z in v))
        if sq(s)>Q(49,4):
            pairs=list(combinations(v,2))
            assert all(sq(sub(a,b))<Q(7,4) for a,b in pairs)
            e=[mul(a,b) for a,b in pairs]
            e2=(sum(z[0] for z in e),sum(z[1] for z in e))
            assert sq(e2)>Q(33,8)**2
            assert prod(sq(z) for z in v)>Q(1,4)
            nonvac+=1
        geo+=1
    total=certs+balances+unit+geo
    print(f'PASS: {certs} exact dual certificates; {balances} balance samples ({active} nonvacuous); {unit} unit product checks; {geo} reciprocal moment samples ({nonvac} nonvacuous; total {total})')
    return total

def revision61_checks():
    from random import Random
    from itertools import combinations_with_replacement, product
    rng=Random(61)
    def prefix(v):
        acc=Q(0); out=[]
        for x in v: acc+=x; out.append(acc)
        return out
    def rows(M,W,V,K,H,J,L,T,U,B):
        return (B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W,9*B-268*H+501*J+83*K-522*L+247*T+8*U-14*V-13*W,36*B-70*H+198*J+13*K-303*L+219*T+28*U-V-W,84*B-12*H+58*J+K-140*L+163*T+56*U,126*B-H+11*J-47*L+93*T+70*U,126*B+J-10*L+37*T+56*U,84*B-L+9*T+28*U,36*B+T+8*U,9*B+U,B)
    def weights(r):
        r=Q(r)
        return rows(1,r,r*(r-1)/2,*(prod(r+j for j in range(k))/F(k) for k in range(3,10)))
    moments=identities=finite=explore=geometry=nonvac=0
    for p in range(7,37):
        for _ in range(10):
            b=[Q(rng.randrange(-12,13),rng.randrange(1,8)) for j in range(p+1)]
            v=b
            for _ in range(8): v=prefix(v)
            B=sum((p+1-j)*x for j,x in enumerate(v))
            assert B==sum(comb(p+9-j,9)*x for j,x in enumerate(b)); moments+=1
            E=v+[B+sum(v),B]+[Q(0)]*8
            for _ in range(8): E=[E[0]]+[E[j-1]+E[j] for j in range(1,len(E))]
            rs=rows(sum(b),sum((p+1-j)*x for j,x in enumerate(b)),sum(comb(p+1-j,2)*x for j,x in enumerate(b)),*(sum(comb(p+k-j,k)*x for j,x in enumerate(b)) for k in range(3,10)))
            for i in range(10):
                assert E[p+i+1]==rs[i]==sum(weights(p+1-j)[i]*x for j,x in enumerate(b)); identities+=2
    for p in range(14,17):
        for k in range(1,p+1):
            for i,w in enumerate(weights(p+1-k),1):
                assert w<=d(p,k,p+i); finite+=1
    # Finite exploration only, not used as a proof of a uniform threshold.
    for p in range(17,51):
        for k in range(1,p+1):
            for i,w in enumerate(weights(p+1-k),1):
                assert w<=d(p,k,p+i); explore+=1
    pts=[(Q(x,8),Q(y,8)) for x in range(4,9) for y in range(-8,9) if x*x+y*y<=64]
    for v in combinations_with_replacement(pts,4):
        if sum(z[0] for z in v)>Q(7,2):
            s=[(1-x)**2+y*y for x,y in v]
            assert sum(s)<1 and prod(s)<Q(1,256); nonvac+=1
        geometry+=1
    total=moments+identities+finite+explore+geometry
    print(f'PASS: {moments} ninth moment identities; {identities} ten-factor row identities; {finite} finite weight comparisons; {explore} exploratory weight comparisons; {geometry} boundary concentration samples ({nonvac} nonvacuous; total {total})')
    return total

def revision62_checks():
    # Exact finite distance certificates, shifted polynomial identities, and boundary transfer.
    def rows(M,W,V,K,H,J,L,T,U,B):
        return (B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W,9*B-268*H+501*J+83*K-522*L+247*T+8*U-14*V-13*W,36*B-70*H+198*J+13*K-303*L+219*T+28*U-V-W,84*B-12*H+58*J+K-140*L+163*T+56*U,126*B-H+11*J-47*L+93*T+70*U,126*B+J-10*L+37*T+56*U,84*B-L+9*T+28*U,36*B+T+8*U,9*B+U,B)
    def weights(r):
        r=Q(r)
        return rows(1,r,r*(r-1)/2,*(prod(r+j for j in range(k))/F(k) for k in range(3,10)))
    certs = [(74979477619200, 491402853737280, 229367143479888, 49084589408600, 6192841579700, 505491753270, 27641894574, 1011925500, 23904600, 330550, 2038), (215822675335680, 96359854844736, 18894771593136, 2129179608144, 151293365936, 6986265048, 207817113, 3802176, 39174, 216, 1), (175347379791360, 80166671101440, 16018152806664, 1831171833036, 131439960602, 6103842381, 181652205, 3303594, 33648, 189, 1), (112212828645120, 54368527115232, 11338856899992, 1336709674740, 97898743718, 4589720037, 136195437, 2429370, 23892, 141, 1), (64907451463680, 34605265115520, 7676063418960, 941597724780, 70572974660, 3334030371, 97889169, 1682190, 15450, 99, 1), (76173492890880, 38663635957920, 8310070114632, 997604817516, 73625862554, 3438834651, 100091397, 1707894, 15576, 99, 1), (137980638069120, 63644840137152, 12785069061288, 1463947391388, 104785374266, 4823376957, 141011661, 2483802, 24144, 141, 1), (201222560689920, 89505495878112, 17473952092824, 1958708998260, 138268123622, 6330489669, 186132765, 3350250, 33828, 189, 1), (234709119469440, 103282448012208, 19987683846660, 2225680146684, 156456093023, 7154760816, 210982359, 3830796, 39237, 216, 1), (244172295037440, 107193313643328, 20704604408496, 2302192167184, 161695057040, 7393438248, 218217153, 3971496, 40830, 224, 1)]
    finite=identities=recurrence=boundary=0
    for r in range(1,18):
        ws=weights(r)
        low=2*(18-r)*comb(35,r-1)
        assert r*ws[0]<=low; finite+=1
        for wi in ws[1:]:
            assert r*wi<=17*low; finite+=1
    for i,coeffs in enumerate(certs):
        assert len(coeffs)==11 and min(coeffs)>=0
        for x in range(11):
            r=18+x; ws=weights(r)
            value=(2*prod(2*r+1-j for j in range(10))-F(10)*r*ws[0]) if i==0 else 362880*(r*ws[0]-ws[i])
            assert value==sum(a*x**j for j,a in enumerate(coeffs)); identities+=1
    for p in range(1,81):
        for k in range(1,p+1):
            assert p*d(p,k,p+1)<=d(p,k,p+2); recurrence+=1
    for j in range(8,56):
        r=Q(j,56)
        if r<=Q(1,7): continue
        for k in range(16):
            q=Q(k,256)
            assert (1+r)*q<r/2; boundary+=1
    total=finite+identities+recurrence+boundary
    print(f'PASS: {finite} small-distance certificates; {identities} shifted polynomial identity checks; {recurrence} valence ratio checks; {boundary} boundary transfers (total {total})')
    return total

def revision63_checks():
    # Exhaustive finite weight cutoff, exact conjugate quarter-ratio certificates,
    # and normalized first-coefficient identities.
    def rows(M,W,V,K,H,J,L,T,U,B):
        return (B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W,9*B-268*H+501*J+83*K-522*L+247*T+8*U-14*V-13*W,36*B-70*H+198*J+13*K-303*L+219*T+28*U-V-W,84*B-12*H+58*J+K-140*L+163*T+56*U,126*B-H+11*J-47*L+93*T+70*U,126*B+J-10*L+37*T+56*U,84*B-L+9*T+28*U,36*B+T+8*U,9*B+U,B)
    def weights(r):
        r=Q(r)
        return rows(1,r,r*(r-1)/2,*(prod(r+j for j in range(k))/F(k) for k in range(3,10)))
    cutoffs={7:[6,3,2,1,0,0,0,0,0,0],8:[6,2,1,0,0,0,0,0,0,0],9:[5,2,0,0,0,0,0,0,0,0],10:[4,1,0,0,0,0,0,0,0,0],11:[3,0,0,0,0,0,0,0,0,0],12:[2,0,0,0,0,0,0,0,0,0],13:[1,0,0,0,0,0,0,0,0,0]}
    finite=ratios=crossings=coeffs=0
    for p,cut in cutoffs.items():
        for i,j in enumerate(cut,1):
            bad=[k for k in range(1,p+1) if weights(p+1-k)[i-1]>d(p,k,p+i)]
            assert max(bad+[0])==j
            for k in range(j+1,p+1):
                assert weights(p+1-k)[i-1]<=d(p,k,p+i);finite+=1
    for x in range(21):
        for y in range(21-x):
            X,Y=Q(x,120),Q(y,120)
            assert 2*X/(Q(1,4)+X)*2*Y/(Q(1,4)+Y)<=Q(1,4);ratios+=1
    for j in range(11):
        for k in range(11-j):
            a,A=1-Q(j,60),1-Q(k,60)
            for B0 in range(4):
                for B1 in range(4):
                    b=a*a+(1-a*a)*Q(B0,3);B=A*A+(1-A*A)*Q(B1,3)
                    q=lambda x:(1+2*a*x+b*x*x)*(1+2*A*x+B*x*x)
                    assert q(-1)<=Q(1,16) and q(-1)<=q(-Q(1,2))/4
                    for u0 in range(1,9):
                        u=Q(u0,12);g=lambda x:x*(x-u)*q(x)
                        assert max(g(-1),g(0))<min(g(-Q(1,2)),g(Q(5,6)));crossings+=1
    from itertools import product
    for a,b,c,d0 in product(range(-2,3),repeat=4):
        poly=[Q(7,3)]
        for v in (a,b,c,d0):
            poly=[poly[0]]+[poly[j]+v*poly[j-1] for j in range(1,len(poly))]+[v*poly[-1]]
        assert poly[1]==(a+b+c+d0)*poly[0];coeffs+=1
    total=finite+ratios+crossings+coeffs
    print(f'PASS: {finite} surviving ten-factor weights; {ratios} quarter ratios; {crossings} strict crossing samples; {coeffs} normalized coefficient identities (total {total})')
    return total

def revision64_checks():
    # Exact certificate for the complementary conjugate-pair fourth row.
    n=0
    for j in range(21):
        for k in range(21):
            a,A=1-Q(j,80),1-Q(k,80)
            c=2*(a+A)
            if not Q(7,2)<=c<=Q(11,3): continue
            assert c+c**3/4<16
            for t in range(3):
                for T in range(3):
                    b=a*a+(1-a*a)*Q(t,2); B=A*A+(1-A*A)*Q(T,2)
                    for v in range(9):
                        u=Q(v,25)
                        q=b+B+4*a*A-u*2*(a*B+A*b)
                        assert 0<=q<=2-u*c+c*c/4
                        assert abs(q)<=16*u+10*abs(1-u*c)
                        n+=1
    assert n>0
    assert Q(11,3)+Q(11,3)**3/4==Q(1727,108)<16
    print(f'PASS: {n} complementary conjugate fourth-row checks and 1 endpoint certificate (total {n+1})')
    return n+1

def revision65_checks():
    # Signed exact deficits; compare independently evaluated weight formula and moment formula.
    certificates={11: (1, [1125660, 384654, 31552, -76533, -71170, -38717, -14952, -4213, -850, -119, -12]), 12: (1, [1637774, 145032, -514255, -602972, -432251, -230560, -95389, -30638, -7479, -1332, -164, -14]), 13: (1, [1400500, -1965291, -3267938, -3037930, -2108322, -1163421, -518980, -186699, -53338, -11754, -1906, -213, -16])}
    count=identities=0
    for p,(scale,vec) in certificates.items():
        for k,v in enumerate(vec,1):
            r=Q(p+1-k)
            M,W,V=1,r,r*(r-1)/2
            K,H,J,L,T,U,B=[prod(r+j for j in range(k0))/F(k0) for k0 in range(3,10)]
            w=B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W
            w2=r**9/362880+r**8/8064+3193*r**7/60480+43*r**6/2880+25381*r**5/17280-41*r**4/1152+161717*r**3/22680-2217*r**2/1120+10957*r/2520-1
            assert w==w2
            assert w-d(p,k,p+1)==scale*v
            count+=1
        for t in range(101):
            for shift in range(11):
                coeff=[Q((t+shift*k*k)%31,7) for k in range(1,p+1)]
                delta=Q(0)
                for k,b in enumerate(coeff,1):
                    r=Q(p+1-k)
                    M,W,V=1,r,r*(r-1)/2
                    K,H,J,L,T,U,B=[prod(r+j for j in range(k0))/F(k0) for k0 in range(3,10)]
                    w=B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W
                    delta+=(w-d(p,k,p+1))*b
                assert delta==scale*sum(v*b for v,b in zip(vec,coeff))
                identities+=1
    total=count+identities
    print(f'PASS: {count} exact first-row weight certificates; {identities} signed balance identities (total {total})')
    return total

def revision67_checks():
    # Independent recurrence and closed-form weight agreement, exact signed balances.
    def rows(M,W,V,K,H,J,L,T,U,B):
        return (B-769*H+1023*J+351*K-769*L-M+255*T+U-97*V-82*W,9*B-268*H+501*J+83*K-522*L+247*T+8*U-14*V-13*W,36*B-70*H+198*J+13*K-303*L+219*T+28*U-V-W,84*B-12*H+58*J+K-140*L+163*T+56*U,126*B-H+11*J-47*L+93*T+70*U,126*B+J-10*L+37*T+56*U,84*B-L+9*T+28*U,36*B+T+8*U,9*B+U,B)
    def weights(r):
        r=Q(r)
        return rows(1,r,r*(r-1)/2,*(prod(r+j for j in range(k))/F(k) for k in range(3,10)))
    certificates={(7, 1): (1, 1, [71610, 26579, 8204, 1961, 318, 21, -4]), (7, 2): (1, 1, [174344, 54658, 9331, -1460, -1519, -454, -60]), (7, 3): (1, 1, [314176, 13183, -65912, -48464, -18880, -4225, -440]), (7, 4): (1, 1, [150684, -519944, -537697, -301088, -105889, -22232, -2170]), (8, 1): (1, 1, [163762, 65968, 22393, 6034, 1171, 124, -8, -6]), (8, 2): (1, 1, [353488, 90260, -8510, -23689, -13556, -4504, -902, -91]), (8, 3): (1, 1, [404652, -357936, -496885, -334376, -147319, -43376, -7914, -696]), (9, 1): (1, 1, [341632, 143430, 49784, 13077, 2090, -36, -130, -41, -8]), (9, 2): (2, 1, [295848, 5384, -92774, -84223, -45887, -17242, -4462, -739, -63]), (10, 1): (2, 1, [326372, 133994, 40707, 5512, -2667, -2261, -892, -226, -39, -5]), (10, 2): (1, 1, [588732, -793974, -1167536, -926833, -522302, -219359, -68324, -15175, -2198, -165])}
    count=identities=transfers=0
    for (p,i),(scale,den,vec) in certificates.items():
        ds=[]
        for k,v in enumerate(vec,1):
            b=[int(j==k) for j in range(p+1)]
            for _ in range(8): b=[sum(b[:j+1]) for j in range(p+1)]
            U=sum((p+1-j)*x for j,x in enumerate(b))
            e=b+[U+sum(b),U]+[0]*8
            for _ in range(8): e=[e[0]]+[e[j-1]+e[j] for j in range(1,len(e))]
            w=weights(p+1-k)[i-1]
            assert e[p+i]==w
            ds.append(w-d(p,k,p+i))
            assert ds[-1]==Q(scale,den)*v
            count+=1
        for t in range(41):
            for h in range(7):
                b=[Q((t+h*k*k)%23,5) for k in range(1,p+1)]
                assert sum(x*y for x,y in zip(ds,b))==Q(scale,den)*sum(x*y for x,y in zip(vec,b))
                identities+=1
    # Check exact coefficient transfers under the normalized two-quadratic factorization.
    def mulpoly(a,b):
        c=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return c
    for a in (Q(0),Q(3,4),Q(7,8),Q(1)):
        for A in (Q(0),Q(3,4),Q(7,8),Q(1)):
            for b in (a*a,1):
                for B in (A*A,1):
                    q=mulpoly([1,2*a,b],[1,2*A,B])
                    for t in range(1,9):
                        u=Q(t,25); P=mulpoly([0,-u,1],q)
                        assert q[0]==1 and q[1]==2*(a+A) and q[2]==b+B+4*a*A and q[3]==2*(a*B+A*b)
                        assert abs(P[1])==u and abs(P[2])==abs(1-u*2*(a+A))
                        assert abs(P[4])==abs(b+B+4*a*A-u*2*(a*B+A*b))
                        assert d(2,1,4)==16 and d(2,2,4)==10
                        transfers+=1
    total=count+identities+transfers
    print(f'PASS: {count} exact deficit weights; {identities} signed balance identities; {transfers} normalized coefficient transfers (total {total})')
    return total

def revision68_checks():
    certificates=[(7, 2, 3, [71610, 26579, 8204, 1961, 318, 21, -4], [174344, 54658, 9331, -1460, -1519, -454, -60]), (7, 3, 5, [71610, 26579, 8204, 1961, 318, 21, -4], [314176, 13183, -65912, -48464, -18880, -4225, -440]), (7, 4, 3, [71610, 26579, 8204, 1961, 318, 21, -4], [150684, -519944, -537697, -301088, -105889, -22232, -2170]), (8, 2, 3, [163762, 65968, 22393, 6034, 1171, 124, -8, -6], [353488, 90260, -8510, -23689, -13556, -4504, -902, -91]), (8, 3, 3, [163762, 65968, 22393, 6034, 1171, 124, -8, -6], [404652, -357936, -496885, -334376, -147319, -43376, -7914, -696]), (9, 2, 1, [341632, 143430, 49784, 13077, 2090, -36, -130, -41, -8], [295848, 5384, -92774, -84223, -45887, -17242, -4462, -739, -63]), (10, 2, 2, [326372, 133994, 40707, 5512, -2667, -2261, -892, -226, -39, -5], [588732, -793974, -1167536, -926833, -522302, -219359, -68324, -15175, -2198, -165])]
    gaps=identities=nonvacuous=0
    for p,i,m,first,later in certificates:
        delta=[m*a-b for a,b in zip(first,later)]
        assert m>=0 and len(delta)==p
        for g in delta:
            assert g>=0
            gaps+=1
        for t in range(43):
            for h in range(9):
                b=[Q((t+h*k*k)%29,7) for k in range(1,p+1)]
                # Include concentrated late coefficients to exercise the implication.
                if h%3==0:
                    b=[x/100000 for x in b[:-1]]+[b[-1]+1]
                f=sum(x*y for x,y in zip(first,b))
                l=sum(x*y for x,y in zip(later,b))
                assert m*f-l==sum(x*y for x,y in zip(delta,b))>=0
                if f<=0:
                    assert l<=0
                    nonvacuous+=1
                identities+=1
    assert nonvacuous>0
    total=gaps+identities
    print(f'PASS: {gaps} exact deficit domination certificates; {identities} signed balance implications ({nonvacuous} nonvacuous; total {total})')
    return total

def revision69_checks():
    from random import Random
    from itertools import product
    rng=Random(69)
    row_coeffs=[[1, 110, 127, -545, 1471, -2561, 2815, -1793, 511, 1, 1], [0, 15, 16, -111, 434, -1037, 1524, -1291, 502, 9, 10], [0, 1, 1, -15, 96, -338, 699, -825, 466, 36, 45], [0, 0, 0, -1, 14, -82, 256, -443, 382, 84, 120], [0, 0, 0, 0, 1, -13, 69, -187, 256, 126, 210], [0, 0, 0, 0, 0, -1, 12, -57, 130, 126, 252], [0, 0, 0, 0, 0, 0, 1, -11, 46, 84, 210], [0, 0, 0, 0, 0, 0, 0, -1, 10, 36, 120], [0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 45], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
    weight_coeffs=[[(1, 1), (-6317, 2520), (405343, 50400), (-185081, 181440), (1776203, 362880), (163, 6912), (94993, 172800), (389, 120960), (787, 60480), (11, 725760), (1, 3628800)], [(0, 1), (759, 140), (11303, 720), (22003, 1260), (2041609, 181440), (11473, 2880), (17857, 17280), (1331, 10080), (17, 1080), (1, 6720), (1, 362880)], [(0, 1), (2421, 140), (13457, 280), (359893, 6720), (128717, 4032), (130403, 11520), (28679, 11520), (13357, 40320), (209, 8064), (53, 80640), (1, 80640)], [(0, 1), (14797, 420), (490117, 5040), (1621027, 15120), (3810553, 60480), (15797, 720), (1693, 360), (1553, 2520), (313, 6720), (13, 7560), (1, 30240)], [(0, 1), (6921, 140), (22895, 168), (72011, 480), (38039, 432), (176609, 5760), (38003, 5760), (17683, 20160), (31, 448), (17, 5760), (1, 17280)], [(0, 1), (1375, 28), (379887, 2800), (107917, 720), (16985, 192), (8951, 288), (97723, 14400), (4661, 5040), (307, 4032), (1, 288), (1, 14400)], [(0, 1), (971, 28), (484921, 5040), (462059, 4320), (550291, 8640), (130507, 5760), (28999, 5760), (14173, 20160), (67, 1120), (49, 17280), (1, 17280)], [(0, 1), (479, 28), (80153, 1680), (269303, 5040), (1943779, 60480), (8341, 720), (377, 144), (941, 2520), (73, 2240), (1, 630), (1, 30240)], [(0, 1), (45, 8), (3533, 224), (39867, 2240), (435893, 40320), (45449, 11520), (10427, 11520), (757, 5760), (59, 5040), (47, 80640), (1, 80640)], [(0, 1), (10, 9), (263, 84), (161353, 45360), (197741, 90720), (6947, 8640), (3229, 17280), (119, 4320), (151, 60480), (23, 181440), (1, 362880)], [(0, 1), (1, 10), (7129, 25200), (1303, 4032), (4523, 22680), (19, 256), (3013, 172800), (1, 384), (29, 120960), (1, 80640), (1, 3628800)]]
    def weight(R,i):
        return sum(Q(a,b)*R**j for j,(a,b) in enumerate(weight_coeffs[i]))
    def prefix(b):
        s=Q(0); out=[]
        for v in b:
            s+=v; out.append(s)
        return out
    def poly_mul(a,b):
        v=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):v[i+j]+=x*y
        return v
    moments=identities=finite=explore=quadratic=0
    for p in range(8,28):
        for t in range(4):
            b=[Q(rng.randrange(-9,10),rng.randrange(1,6)) for _ in range(p+1)]
            v=b
            for _ in range(9):v=prefix(v)
            E=sum((p+1-j)*x for j,x in enumerate(v))
            assert E==sum(comb(p+10-j,10)*x for j,x in enumerate(b));moments+=1
            envelope=v+[E+sum(v),E]+[Q(0)]*9
            for _ in range(9):envelope=[envelope[0]]+[envelope[j-1]+envelope[j] for j in range(1,len(envelope))]
            ms=[sum(b),sum((p+1-j)*x for j,x in enumerate(b)),sum(comb(p+1-j,2)*x for j,x in enumerate(b))]+[sum(comb(p+k-j,k)*x for j,x in enumerate(b)) for k in range(3,11)]
            for i,row in enumerate(row_coeffs):
                assert envelope[p+i+1]==sum(c*x for c,x in zip(row,ms))
                assert envelope[p+i+1]==sum(weight(p+1-j,i)*x for j,x in enumerate(b));identities+=2
    for p in range(16,35):
        for k in range(1,p+1):
            for i in range(11):
                assert weight(p+1-k,i)<=d(p,k,p+i+1)
                if p<=18:finite+=1
                else:explore+=1
    vals=[Q(-1),Q(-1,2),Q(0),Q(1,2),Q(1)]
    for v,w,V,W in product(vals,repeat=4):
        R=[1,v,w,0]; out=poly_mul(R,[1,V,W])
        assert out[:4]==[1,v+V,w+W+v*V,v*W+V*w];quadratic+=1
        for x in vals:
            assert sum(c*x**i for i,c in enumerate(out))==(1+v*x+w*x*x)*(1+V*x+W*x*x);quadratic+=1
    total=moments+identities+finite+explore+quadratic
    print(f'PASS: {moments} tenth moment checks; {identities} eleven-factor row identities; {finite} finite weight comparisons; {explore} exploratory weight comparisons; {quadratic} quadratic factor identities (total {total})')
    return total

def revision70_checks():
    # Exact coefficient comparison of shifted certificates, not sampled positivity.
    weights=[[(1, 1), (-6317, 2520), (405343, 50400), (-185081, 181440), (1776203, 362880), (163, 6912), (94993, 172800), (389, 120960), (787, 60480), (11, 725760), (1, 3628800)], [(0, 1), (759, 140), (11303, 720), (22003, 1260), (2041609, 181440), (11473, 2880), (17857, 17280), (1331, 10080), (17, 1080), (1, 6720), (1, 362880)], [(0, 1), (2421, 140), (13457, 280), (359893, 6720), (128717, 4032), (130403, 11520), (28679, 11520), (13357, 40320), (209, 8064), (53, 80640), (1, 80640)], [(0, 1), (14797, 420), (490117, 5040), (1621027, 15120), (3810553, 60480), (15797, 720), (1693, 360), (1553, 2520), (313, 6720), (13, 7560), (1, 30240)], [(0, 1), (6921, 140), (22895, 168), (72011, 480), (38039, 432), (176609, 5760), (38003, 5760), (17683, 20160), (31, 448), (17, 5760), (1, 17280)], [(0, 1), (1375, 28), (379887, 2800), (107917, 720), (16985, 192), (8951, 288), (97723, 14400), (4661, 5040), (307, 4032), (1, 288), (1, 14400)], [(0, 1), (971, 28), (484921, 5040), (462059, 4320), (550291, 8640), (130507, 5760), (28999, 5760), (14173, 20160), (67, 1120), (49, 17280), (1, 17280)], [(0, 1), (479, 28), (80153, 1680), (269303, 5040), (1943779, 60480), (8341, 720), (377, 144), (941, 2520), (73, 2240), (1, 630), (1, 30240)], [(0, 1), (45, 8), (3533, 224), (39867, 2240), (435893, 40320), (45449, 11520), (10427, 11520), (757, 5760), (59, 5040), (47, 80640), (1, 80640)], [(0, 1), (10, 9), (263, 84), (161353, 45360), (197741, 90720), (6947, 8640), (3229, 17280), (119, 4320), (151, 60480), (23, 181440), (1, 362880)], [(0, 1), (1, 10), (7129, 25200), (1303, 4032), (4523, 22680), (19, 256), (3013, 172800), (1, 384), (29, 120960), (1, 80640), (1, 3628800)]]
    certs=[[3889580792993280000, 3540925196428608000, 1294389748343335680, 268601083516200864, 36242888895540272, 3398616922368360, 229003168340980, 11229254964972, 399017453736, 10042193040, 170162740, 1744764, 8192], [25110959494118400, 11242554159078720, 2242783507379760, 261854244912056, 19742229741200, 998858599850, 34058852625, 762435693, 10486950, 77680, 265, 1], [21500654522457600, 9810902130439680, 1987684682841360, 234934994628876, 17877437541580, 910161121085, 31122896910, 695635923, 9487920, 68835, 230, 1], [14858875621094400, 7118812344813120, 1497160996392240, 182016000354216, 14133708230200, 728688238550, 25019854755, 555094533, 7369050, 49980, 155, 1], [7778507842425600, 4203093345900480, 957540339535680, 122917226283936, 9892940356780, 520416769760, 17933315505, 390247113, 4862370, 27510, 65, 1], [5465323973491200, 3202653532806720, 763515093662928, 100705174993416, 8231478738880, 435619302110, 14944893999, 318506133, 3740970, 17220, 23, 1], [10144601030592000, 5066442707486400, 1096474023052560, 135840619227936, 10657240308160, 550141796420, 18690704025, 402370113, 4971990, 27930, 65, 1], [18156098382912000, 8323137184795200, 1690906391701200, 199997715377736, 15191774700640, 769453653590, 26041870995, 571009413, 7506210, 50460, 155, 1], [24354306238752000, 10860494110480800, 2157405638102280, 250722292420956, 18804196087510, 945516215195, 31989201090, 708500343, 9588090, 69105, 230, 1], [27106844026752000, 11992328760700800, 2366453325905280, 273560534935656, 20438551767740, 1025567723690, 34707044505, 771656493, 10549410, 77760, 265, 1], [27786071888064000, 12272606509538880, 2418408672676704, 279258029927996, 20847871497200, 1045697554145, 35393338722, 787673403, 10794300, 79975, 274, 1]]
    weights=[[Q(a,b) for a,b in row] for row in weights]
    def poly_add(a,b):
        v=[Q(0)]*max(len(a),len(b))
        for j,c in enumerate(a):v[j]+=c
        for j,c in enumerate(b):v[j]+=c
        return v
    def poly_mul(a,b):
        v=[Q(0)]*(len(a)+len(b)-1)
        for j,c in enumerate(a):
            for k,e in enumerate(b):v[j+k]+=c*e
        return v
    def shift(a):
        return [sum(a[j]*comb(j,i)*20**(j-i) for j in range(i,len(a))) for i in range(len(a))]
    def weight(R,i):return sum(c*R**j for j,c in enumerate(weights[i]))
    small=coeffs=ratios=0
    for R in range(1,20):
        k=20-R
        lower=Q(2*k*comb(39,R-1),R)
        assert weight(R,0)<=lower;small+=1
        for i in range(1,11):
            assert weight(R,i)<=19*lower;small+=1
    falling=[Q(2)]
    for j in range(12):falling=poly_mul(falling,[1-j,2])
    target=poly_add(falling,[Q(0)]+[-F(12)*c for c in weights[0]])
    expressions=[target]+[poly_add([Q(0)]+[F(10)*c for c in weights[0]],[-F(10)*c for c in row]) for row in weights[1:]]
    for expr,cert in zip(expressions,certs):
        actual=shift(expr)
        assert len(actual)==len(cert)
        for a,b in zip(actual,cert):
            assert a==b and b>=0;coeffs+=1
    for p in range(19,51):
        for k in range(1,p+1):
            R=p+1-k
            first=d(p,k,p+1)
            assert first>=weight(R,0)
            assert d(p,k,p+2)>=p*first;ratios+=2
            for i in range(1,11):
                assert weight(R,i)<=(19*first if R<=19 else R*weight(R,0))
                assert weight(R,i)<=d(p,k,p+i+1);ratios+=2
    total=small+coeffs+ratios
    print(f'PASS: {small} small-distance bounds; {coeffs} exact shifted certificate coefficients; {ratios} exploratory uniform comparisons (total {total})')
    return total

def revision71_checks():
    from random import Random
    rng=Random(71)
    vectors={13: [11141896, 3207911, -657768, -1797338, -1558846, -939753, -436816, -160124, -46029, -10132, -1640, -186, -15], 14: [14579481, -2151644, -9744769, -10623438, -8062883, -4814956, -2339073, -930556, -301109, -77853, -15604, -2314, -239, -17], 15: [5808944, -34655124, -51316214, -48894334, -36376308, -22239968, -11363446, -4866858, -1738090, -511214, -121295, -22477, -3096, -296, -19]}
    tail=coeffs=jets=0
    for p,vec in vectors.items():
        rows=[]
        for k in range(1,p+1):
            v=[int(j==k) for j in range(p+1)]
            for _ in range(9):
                v=[sum(v[:j+1]) for j in range(p+1)]
            E=sum((p+1-j)*x for j,x in enumerate(v))
            a=v+[E+sum(v),E]+[0]*9
            for _ in range(9):
                a=[a[0]]+[a[j-1]+a[j] for j in range(1,len(a))]
            assert a[p+1]-d(p,k,p+1)==vec[k-1];coeffs+=1
            rows.append(a[p+1])
            for i in range(2,12):
                assert a[p+i]<=d(p,k,p+i);tail+=1
        for _ in range(1000):
            b=[Q(rng.randrange(0,25),rng.randrange(1,9)) for _ in range(p)]
            gap=sum((x-d(p,k,p+1))*y for k,(x,y) in enumerate(zip(rows,b),1))
            assert gap==sum(c*y for c,y in zip(vec,b));jets+=1
    total=tail+coeffs+jets
    print(f'PASS: {tail} eleven-factor tail weights; {coeffs} exact first-row deficits; {jets} signed jet identities (total {total})')
    return total

def revision72_checks():
    gap=ratio=diagonal=0
    for p in range(1,31):
        for k in range(1,p+1):
            for n in range(p+1,p+16):
                lhs=(n+1-p)*(n+p+1)*(n*n-k*k)-(n+p)*(n-p)*((n+1)**2-k*k)
                assert lhs==(p-k)*(p+k)*(2*n+1)>=0
                gap+=1
                a,b=d(p,k,n),d(p,k,n+1)
                assert (n+p)*a<=(n+1-p)*b
                ratio+=1
                if k==p:
                    assert (n+p)*a==(n+1-p)*b
                    diagonal+=1
    total=gap+ratio+diagonal
    print(f'PASS: {gap} exact cross gaps; {ratio} sharp target growth comparisons; {diagonal} diagonal equalities (total {total})')
    return total

def revision73_checks():
    factors=weights=diagonal=majorants=0
    for p in range(1,21):
        for n in range(p+1,p+7):
            g=Q(1)
            base=[d(p,k,n) for k in range(1,p+1)]
            for t in range(0,13):
                if t:
                    j=n+t-1
                    g*=Q(j+p,j+1-p)
                assert g==Q(comb(n+t+p-1,2*p-1),comb(n+p-1,2*p-1))>0
                factors+=1
                dest=[d(p,k,n+t) for k in range(1,p+1)]
                for x,y in zip(base,dest):
                    assert g*x<=y
                    weights+=1
                assert g*base[-1]==dest[-1]
                diagonal+=1
                for seed in range(4):
                    b=[Q((k*(seed+1)+t)%9,seed+1) for k in range(1,p+1)]
                    assert g*sum(x*a for x,a in zip(base,b))<=sum(y*a for y,a in zip(dest,b))
                    majorants+=1
    total=factors+weights+diagonal+majorants
    print(f'PASS: {factors} closed growth products; {weights} iterated weight bounds; {diagonal} diagonal equalities; {majorants} majorant bounds (total {total})')
    return total

def revision74_checks():
    diagonal=individual=majorants=phase=nonvacuous=0
    for p in range(1,19):
        for n in range(p+1,p+7):
            base=[d(p,k,n) for k in range(1,p+1)]
            g=Q(1)
            for t in range(11):
                if t:
                    g*=Q(n+t-1+p,n+t-p)
                dest=[d(p,k,n+t) for k in range(1,p+1)]
                assert g*base[-1]==dest[-1]
                diagonal+=1
                for x,y in zip(base,dest):
                    assert dest[-1]*x<=base[-1]*y
                    individual+=1
                for seed in range(3):
                    b=[Q((k+seed*t)%11,seed+1) for k in range(1,p+1)]
                    assert dest[-1]*sum(x*w for x,w in zip(base,b))<=base[-1]*sum(y*w for y,w in zip(dest,b))
                    majorants+=1
    for i in range(-20,21):
        for j in range(-20,21):
            a,A=Q(i,20),Q(j,20)
            for u in (Q(1,7),Q(1,5),Q(1,4),Q(8,25)):
                if Q(691,224)*u<u*2*(a+A):
                    assert a>0 and A>0
                    nonvacuous+=1
                phase+=1
    total=diagonal+individual+majorants+phase
    print(f'PASS: {diagonal} exact diagonal identities; {individual} normalized weight bounds; {majorants} normalized majorants; {phase} signed phase implications ({nonvacuous} nonvacuous; total {total})')
    return total

def revision76_checks():
    cut={8: [7, 4, 2, 1], 9: [7, 3, 1], 10: [6, 2, 1], 11: [5, 1], 12: [3, 1], 13: [2], 14: [1], 15: [1]}
    weights=survivors=boundary=pair=four=0
    for p,ks in cut.items():
        actual=[0]*11
        for k in range(1,p+1):
            R=p+1-k
            v=[int(j==k) for j in range(p+1)]
            for _ in range(9):v=[sum(v[:j+1]) for j in range(p+1)]
            E=sum((p+1-j)*x for j,x in enumerate(v))
            a=v+[E+sum(v),E]+[0]*9
            for _ in range(9):a=[a[0]]+[a[j-1]+a[j] for j in range(1,len(a))]
            U=comb(R+9,10); M=comb(R+8,9)
            for i in range(1,12):
                closed=(comb(9,i-1)*(U+M) if 0<=i-1<=9 else 0)+(comb(9,i-2)*U if 0<=i-2<=9 else 0)
                closed+=sum(comb(9,j)*comb(R+i-j+7,8) for j in range(i,10) if R+i-j>=1)
                assert closed==a[p+i];weights+=1
                D=d(p,k,p+i)
                cutoff=ks[i-1] if i<=len(ks) else 0
                if closed>D:actual[i-1]=k
                if k>cutoff:
                    assert closed<=D;survivors+=1
        assert actual==ks+[0]*(11-len(ks));boundary+=11
    for c in (Q(1,8),Q(1,4),Q(1,2),Q(1),Q(2)):
        for i in range(21):
            for j in range(21):
                x,y=Q(i,20),Q(j,20)
                assert (x+y)**2*(c+x)*(c+y)-x*y*(2*c+x+y)**2==c*(c+x+y)*(x-y)**2
                assert x/(c+x)*y/(c+y)<=((x+y)/(2*c+x+y))**2
                pair+=2
    for i in range(21):
        for j in range(21-i):
            for k in range(21-i-j):
                for l in range(21-i-j-k):
                    v=[Q(t,40) for t in (i,j,k,l)]
                    result=prod(2*x/(Q(1,4)+x) for x in v)
                    assert result<=16* (sum(v)/(1+sum(v)))**4<=Q(16,81)
                    four+=1
    assert prod(2*Q(1,8)/(Q(1,4)+Q(1,8)) for _ in range(4))==Q(16,81)
    total=weights+survivors+boundary+pair+four+1
    print(f'PASS: {weights} independent eleven-factor weights; {survivors} surviving weights; {boundary} cutoff boundaries; {pair} pair identities/inequalities; {four} four-deficit bounds and 1 equality (total {total})')
    return total

def revision77_checks():
    from math import gcd,lcm
    from functools import reduce
    vectors={8: ([[387430, 148132, 48968, 13343, 2793, 390, 19, -5], [950726, 326512, 75084, 1973, -7028, -3228, -736, -81], [1861746, 237014, -277650, -263487, -128037, -39258, -7307, -651], [755283, -1232145, -1496841, -968511, -415974, -119486, -21138, -1773]], [(1, 1), (1, 1), (1, 1), (2, 1)]), 9: ([[891108, 367098, 131948, 39652, 9399, 1586, 136, -14, -7], [985785, 304003, 25352, -42426, -33056, -13978, -3824, -656, -58], [2800116, -1211922, -2259130, -1734057, -886383, -320222, -79974, -12627, -975]], [(1, 1), (2, 1), (1, 1)]), 10: ([[1893336, 817464, 305082, 93188, 21241, 2787, -162, -186, -51, -9], [3548966, 585900, -570298, -690581, -438708, -193697, -61796, -13899, -2032, -155], [61534, -10982940, -13028877, -9734794, -5317742, -2182923, -665091, -143834, -19998, -1375]], [(1, 1), (1, 1), (1, 1)]), 11: ([[3735830, 1625246, 581028, 147135, 10994, -12142, -7643, -2591, -584, -92, -11], [4782536, -2022138, -4370535, -3900922, -2431551, -1148340, -416073, -113716, -22425, -2912, -198]], [(1, 1), (1, 1)]), 12: ([[6810976, 2755202, 726337, -53496, -208583, -148396, -68814, -23329, -5857, -1066, -137, -13], [139870, -17526751, -22634554, -18998236, -12134554, -6132941, -2467988, -782187, -190100, -33718, -3968, -245]], [(1, 1), (1, 1)])}
    mult={8: [3, 5, 2], 9: [2, 4], 10: [2, 1], 11: [2], 12: [1]}
    exact=dual=jets=single=quad=0
    for p,(rows,scales) in vectors.items():
        for i,(row,(g,den)) in enumerate(zip(rows,scales),1):
            for k in range(1,p+1):
                R=p+1-k
                U=comb(R+9,10);M=comb(R+8,9)
                W=(comb(9,i-1)*(U+M) if 0<=i-1<=9 else 0)+(comb(9,i-2)*U if 0<=i-2<=9 else 0)
                W+=sum(comb(9,j)*comb(R+i-j+7,8) for j in range(i,10) if R+i-j>=1)
                assert W-d(p,k,p+i)==Q(g,den)*row[k-1];exact+=1
        for m,row in zip(mult[p],rows[1:]):
            assert all(y<=m*x for x,y in zip(rows[0],row));dual+=p
            for t in range(400):
                b=[Q((t*(j+3)+j*j)%23,1+(j+t)%7) for j in range(p)]
                if t%4==0:b=[Q(0)]*(p-1)+[Q(t+1)]
                a=sum(x*y for x,y in zip(rows[0],b));v=sum(x*y for x,y in zip(row,b))
                assert v<=m*a
                if a<=0:assert v<=0
                jets+=1
    pts=[]
    for x in range(-20,21):
        for y in range(-20,21):
            a,b=Q(x,20),Q(y,20);s=a*a+b*b
            if s>1:continue
            de=1-a;num=1-2*a+s;den=1-a+s/4
            assert den>0 and num/den<=2*de/(Q(1,4)+de)
            assert 2*de*den-num*(Q(1,4)+de)==(1-s)*(de/2+Q(1,4));single+=1
            if a>=Q(7,8):pts.append((a,b))
    for a in pts:
        for b in pts:
            for c in pts[::2]:
                for e in pts[::3]:
                    roots=(a,b,c,e)
                    if sum(z[0] for z in roots)<Q(7,2):continue
                    num=prod((1-x)**2+y*y for x,y in roots)
                    den=prod((1-x/2)**2+y*y/4 for x,y in roots)
                    assert den>0 and 81*num<=16*den;quad+=1
    total=exact+dual+jets+single+quad
    print(f'PASS: {exact} exact eleven-factor deficits; {dual} dual domination checks; {jets} jet comparisons; {single} complex factor ratios; {quad} complex quartic ratio checks (total {total})')
    return total

def revision78_checks():
    from itertools import combinations, product
    adj=cross=ident=concentrated=phase=0
    def aw(p,k,n): return d(p,k,n)*(n*n-k*k)
    for p in range(1,26):
        for n in range(p+1,p+9):
            for t in range(6):
                g=prod(Q(n+p+j+1,n-p+j) for j in range(t))
                for k in range(1,p+1):
                    assert aw(p,k,n+t)==g*aw(p,k,n);adj+=1
                    assert aw(p,k,n+t)*aw(p,p,n)==aw(p,k,n)*aw(p,p,n+t);cross+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def sm(xs):
        s=(Q(0),Q(0))
        for x in xs:s=add(s,x)
        return s
    pts=[(Q(x,10),Q(y,10)) for x in range(5,11) for y in range(-8,9) if x*x+y*y<=100]
    for roots in product(pts,pts[::7],pts[::11],pts[::13]):
        s=sm(roots);s2=mul(s,s);s3=mul(s2,s)
        e2=sm(mul(roots[i],roots[j]) for i,j in combinations(range(4),2))
        e3=sm(mul(mul(roots[i],roots[j]),roots[k]) for i,j,k in combinations(range(4),3))
        pairs=[(sub(roots[i],roots[j]),sm(roots[k] for k in range(4) if k not in (i,j))) for i,j in combinations(range(4),2)]
        x=sub(e2,scale(s2,Q(3,8)));y=sub(e3,scale(s3,Q(1,16)))
        assert x==scale(sm(mul(z,z) for z,w in pairs),Q(-1,8))
        assert y==scale(sm(mul(mul(z,z),add(scale(s,Q(1,48)),scale(w,Q(1,12)))) for z,w in pairs),-1);ident+=2
        if sq(s)<=Q(49,4):continue
        assert sq(x)<Q(15,32)**2 and sq(y)<Q(15,16)**2;concentrated+=2
        for u,r in [((Q(1,4),Q(0)),Q(1,4)),((Q(0),Q(1,5)),Q(1,5)),((Q(3,20),Q(1,5)),Q(1,4))]:
            assert sq(u)==r*r
            z=sub(sub(e2,mul(u,e3)),mul(s2,sub((Q(3,8),Q(0)),scale(mul(u,s),Q(1,16)))))
            assert z==sub(x,mul(u,y)) and sq(z)<(Q(15,32)+Q(15,16)*r)**2;phase+=1
    total=adj+cross+ident+concentrated+phase
    print(f'PASS: {adj} adjusted target identities; {cross} cross separations; {ident} centered moment identities; {concentrated} concentrated moment bounds; {phase} fourth expression bounds (total {total})')
    return total

def revision79_checks():
    from itertools import combinations, product
    exact=sandwich=endpoint=partition=combined=phase=0
    for p in range(1,25):
        for n in range(p+1,p+7):
            for t in range(5):
                m=n+t;g=prod(Q(n+p+j+1,n-p+j) for j in range(t))
                for a in [tuple(Q(1) for k in range(1,p+1)),tuple(Q(k*k,1+k) for k in range(1,p+1)),tuple(Q(k==1) for k in range(1,p+1)),tuple(Q(k==p) for k in range(1,p+1))]:
                    bn=sum(d(p,k,n)*a[k-1] for k in range(1,p+1));bm=sum(d(p,k,m)*a[k-1] for k in range(1,p+1))
                    hn=sum(d(p,k,n)*(n*n-k*k)*a[k-1] for k in range(1,p+1));hm=sum(d(p,k,m)*(m*m-k*k)*a[k-1] for k in range(1,p+1))
                    assert hm==g*hn;exact+=1
                    assert (n*n-p*p)*bn<=hn<=(n*n-1)*bn and (m*m-p*p)*bm<=hm<=(m*m-1)*bm;sandwich+=4
                    assert g*(n*n-p*p)*bn<=(m*m-p*p)*bm and (m*m-1)*bm<=g*(n*n-1)*bn;endpoint+=2
                    if a==tuple(Q(k==p) for k in range(1,p+1)):assert g*(n*n-p*p)*bn==(m*m-p*p)*bm
                    if a==tuple(Q(k==1) for k in range(1,p+1)):assert (m*m-1)*bm==g*(n*n-1)*bn
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def sm(xs):
        s=(Q(0),Q(0))
        for x in xs:s=add(s,x)
        return s
    pts=[(Q(x,10),Q(y,10)) for x in range(5,11) for y in range(-8,9) if x*x+y*y<=100]
    one=(Q(1),Q(0));two=(Q(2),Q(0))
    for roots in product(pts,pts[::7],pts[::11],pts[::13]):
        s=sm(roots);s2=mul(s,s);s3=mul(s2,s)
        e2=sm(mul(roots[i],roots[j]) for i,j in combinations(range(4),2))
        e3=sm(mul(mul(roots[i],roots[j]),roots[k]) for i,j,k in combinations(range(4),3))
        pairs=[(sub(roots[i],roots[j]),sub(sm(roots[k] for k in range(4) if k not in (i,j)),add(roots[i],roots[j]))) for i,j in combinations(range(4),2)]
        dispersion=sum(sq(z) for z,w in pairs)
        a,b,c,e=roots
        assert dispersion-sq(sub(add(c,e),add(a,b)))==2*(sq(sub(a,b))+sq(sub(c,e)));partition+=1
        for u,radius in [((Q(1,4),Q(0)),Q(1,4)),((Q(3,20),Q(1,5)),Q(1,4))]:
            us=mul(u,s)
            error=sub(sub(e2,mul(u,e3)),mul(s2,sub((Q(3,8),Q(0)),scale(us,Q(1,16)))))
            assert error==sm(mul(mul(z,z),add(scale(sub(us,two),Q(1,16)),scale(mul(u,w),Q(1,24)))) for z,w in pairs);combined+=1
            if sq(s)<=Q(49,4):continue
            assert dispersion<Q(15,4) and all(sq(w)<4 for z,w in pairs)
            # Exact radical inequality ||error|| < A+B*sqrt(q), with no floating point.
            A=Q(15,64)+Q(5,16)*radius;B=Q(15,64);q=sq(sub(one,us));gap=sq(error)-A*A-B*B*q
            assert gap<0 or (gap>=0 and gap*gap<4*A*A*B*B*q);phase+=1
    total=exact+sandwich+endpoint+partition+combined+phase
    print(f'PASS: {exact} exact adjusted majorants; {sandwich} sandwich bounds; {endpoint} endpoint growth bounds; {partition} pair-partition identities; {combined} combined moment identities; {phase} phase-sensitive bounds (total {total})')
    return total

def revision80_checks():
    from itertools import combinations, product
    cross=order=tangent=partition=cubic=fourth=phase=0
    for p in range(1,21):
        for n in range(p+1,p+5):
            for t in range(5):
                m=n+t
                for k in range(1,p+1):
                    for l in range(k,p+1):
                        A=(m*m-k*k)*(n*n-l*l);B=(n*n-k*k)*(m*m-l*l)
                        assert B-A==(m*m-n*n)*(l*l-k*k);cross+=1
                        X=d(p,k,m)*d(p,l,n);Y=d(p,k,n)*d(p,l,m)
                        assert A*X==B*Y and Y<=X;order+=1
    for i,j,k in product(range(21),repeat=3):
        x,y,z=Q(i,10),Q(j,10),Q(k,10)
        if x*x+y*y+z*z>Q(15,4):continue
        assert z*(Q(15,4)-z*z)<=3 and x*y*z<=Q(3,2);tangent+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def sm(xs):
        s=(Q(0),Q(0))
        for x in xs:s=add(s,x)
        return s
    pts=[(Q(x,10),Q(y,10)) for x in range(6,11) for y in range(-7,8) if x*x+y*y<=100]
    for roots in product(pts,pts[::8],pts[::11],pts[::15]):
        a,b,c,e=roots;s=sm(roots);s2=mul(s,s);s3=mul(s2,s)
        pairs=[sub(roots[i],roots[j]) for i,j in combinations(range(4),2)]
        S=sm(mul(z,z) for z in pairs);disp=sum(sq(z) for z in pairs)
        parts=[sub(add(a,b),add(c,e)),sub(add(a,c),add(b,e)),sub(add(a,e),add(b,c))]
        assert sum(sq(z) for z in parts)==disp;partition+=1
        C=scale(mul(mul(*parts[:2]),parts[2]),Q(1,8))
        e2=sm(mul(roots[i],roots[j]) for i,j in combinations(range(4),2))
        e3=sm(mul(mul(roots[i],roots[j]),roots[k]) for i,j,k in combinations(range(4),3))
        assert add(sub(e3,scale(s3,Q(1,16))),scale(mul(s,S),Q(1,16)))==C;cubic+=1
        for u in [(Q(1,4),Q(0)),(Q(3,20),Q(1,5))]:
            v=sub(mul(s,u),(Q(2),Q(0)))
            E=sub(sub(e2,mul(u,e3)),mul(s2,sub((Q(3,8),Q(0)),scale(mul(u,s),Q(1,16)))))
            assert E==sub(scale(mul(v,S),Q(1,16)),mul(u,C));fourth+=1
            if sq(s)<=Q(49,4):continue
            assert sq(C)<=Q(9,256)
            A=Q(3,64);B=Q(15,64);q=sq(v);gap=sq(E)-A*A-B*B*q
            assert gap<=0 or gap*gap<=4*A*A*B*B*q;phase+=1
    total=cross+order+tangent+partition+cubic+fourth+phase
    print(f'PASS: {cross} input-order cross gaps; {order} exact relative growth comparisons; {tangent} cubic tangent certificates; {partition} partition identities; {cubic} centered cubic identities; {fourth} fourth expression identities; {phase} improved complex bounds (total {total})')
    return total

def revision81_checks():
    from itertools import combinations, product
    ceiling=budget=scalar=dispersion=adaptive=moderate=0
    for p in range(1,21):
        for n in range(p+1,p+5):
            for t in range(5):
                m=n+t
                for k in range(1,p+1):
                    for l in range(k,p+1):
                        X=d(p,k,m)*d(p,l,n)*(n*n-l*l)
                        Y=d(p,k,n)*(n*n-k*k)*d(p,l,m)
                        assert X<=Y and (m*m-k*k)*X==(m*m-l*l)*Y;ceiling+=1
    for i,j,k in product(range(21),repeat=3):
        x,y,z=Q(i,10),Q(j,10),Q(k,10);L=x*x+y*y+z*z
        if L>Q(15,4):continue
        assert (x+y+z)**2<=3*L and x+y+z<=Q(27,8)
        assert 9*x*y*z<=(x+y+z)*(x*y+x*z+y*z) and x*y+x*z+y*z<=L
        assert x*y*z<=3*L/8;budget+=1
    for i,j in product(range(350,366),range(33)):
        s,r=Q(i,100),Q(j,100)
        for t in [max(Q(0),1-r*s),max(Q(0),1-r*s)+Q(1,20),Q(1),Q(2)]:
            if r*s+t<1:continue
            assert 1+s*s/4+t+3*(16-s*s)*r/64<=16*r+10*t;scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def sm(xs):
        s=(Q(0),Q(0))
        for x in xs:s=add(s,x)
        return s
    def sum_sqrt_bound(lhs2,a2,b2):
        assert min(lhs2,a2,b2)>=0
        g=lhs2-a2-b2
        return g<=0 or g*g<=4*a2*b2
    pts=[(Q(x,20),Q(y,20)) for x in range(15,21) for y in range(-10,11) if x*x+y*y<=400]
    for roots in product(pts,pts[::13],pts[::17],pts[::19]):
        s=sm(roots);ss=sq(s);L=16-ss
        ds=sum(sq(sub(roots[i],roots[j])) for i,j in combinations(range(4),2))
        assert ds<=L;dispersion+=1
        if ss<=Q(49,4):continue
        e2=sm(mul(roots[i],roots[j]) for i,j in combinations(range(4),2))
        e3=sm(mul(mul(roots[i],roots[j]),roots[k]) for i,j,k in combinations(range(4),3))
        for u in [(Q(1,4),Q(0)),(Q(7,25),Q(0)),(Q(3,20),Q(1,5))]:
            us=mul(u,s);v=sub(us,(Q(2),Q(0)));F4=sub(e2,mul(u,e3))
            M=mul(mul(s,s),sub((Q(3,8),Q(0)),scale(us,Q(1,16))))
            E=sub(F4,M)
            assert sum_sqrt_bound(sq(E),(L/16)**2*sq(v),(3*L/64)**2*sq(u));adaptive+=1
            if ss<=Q(73,20)**2:
                assert sq(u)<=Q(8,25)**2
                assert sum_sqrt_bound(sq(F4),256*sq(u),100*sq(sub((Q(1),Q(0)),us)));moderate+=1
    assert moderate>0 and adaptive>0
    total=ceiling+budget+scalar+dispersion+adaptive+moderate
    print(f'PASS: {ceiling} relative input ceilings; {budget} adaptive cubic budgets; {scalar} scalar exclusions; {dispersion} dispersion budgets; {adaptive} adaptive complex bounds; {moderate} nonvacuous moderate fourth-row comparisons (total {total})')
    return total

def revision82_checks():
    from itertools import product
    from random import Random
    vectors={8: [387430, 148132, 48968, 13343, 2793, 390, 19, -5], 9: [891108, 367098, 131948, 39652, 9399, 1586, 136, -14, -7], 10: [1893336, 817464, 305082, 93188, 21241, 2787, -162, -186, -51, -9], 11: [3735830, 1625246, 581028, 147135, 10994, -12142, -7643, -2591, -584, -92, -11], 12: [6810976, 2755202, 726337, -53496, -208583, -148396, -68814, -23329, -5857, -1066, -137, -13], 13: [11141896, 3207911, -657768, -1797338, -1558846, -939753, -436816, -160124, -46029, -10132, -1640, -186, -15], 14: [14579481, -2151644, -9744769, -10623438, -8062883, -4814956, -2339073, -930556, -301109, -77853, -15604, -2314, -239, -17], 15: [5808944, -34655124, -51316214, -48894334, -36376308, -22239968, -11363446, -4866858, -1738090, -511214, -121295, -22477, -3096, -296, -19]}
    rng=Random(82)
    weights=balances=relative=deficits=quartic=0
    for p,vec in vectors.items():
        rows=[]
        for i in range(1,12):
            row=[]
            for k in range(1,p+1):
                R=p+1-k;U=comb(R+9,10);M=comb(R+8,9)
                W=(comb(9,i-1)*(U+M) if 0<=i-1<=9 else 0)+(comb(9,i-2)*U if 0<=i-2<=9 else 0)
                W+=sum(comb(9,j)*comb(R+i-j+7,8) for j in range(i,10) if R+i-j>=1)
                row.append(W-d(p,k,p+i))
                if i==1:assert row[-1]==vec[k-1]
                weights+=1
            rows.append(row)
        # Explicit nonnegative rational jets with the first balance made true.
        for j in range(100):
            b=[Q(rng.randrange(0,25),rng.randrange(1,8)) for _ in range(p)]
            gap=sum(x*y for x,y in zip(vec,b))
            if gap>0:b[-1]+=gap/(-vec[-1])
            assert sum(x*y for x,y in zip(vec,b))<=0
            for row in rows:
                assert sum(x*y for x,y in zip(row,b))<=0;balances+=1
    for p in range(1,16):
        n=p+1
        for t in range(1,5):
            m=n+t
            for k in range(1,p+1):
                for l in range(k,p+1):
                    a=d(p,k,n)*d(p,l,m);b=d(p,k,m)*d(p,l,n)
                    assert a<=b and b*(n*n-l*l)<=a*(n*n-k*k);relative+=1
    for i,j,k,l in product(range(15),repeat=4):
        if i+j+k+l>14:continue
        x=[Q(v,40) for v in (i,j,k,l)]
        assert prod(2*v/(Q(1,4)+v) for v in x)<=Q(196,729)**2;deficits+=1
    assert prod(2*Q(7,80)/(Q(1,4)+Q(7,80)) for _ in range(4))==Q(196,729)**2
    deficits+=1
    pts=[(Q(x,40),Q(y,40)) for x in range(35,41) for y in range(-20,21) if x*x+y*y<=1600]
    for roots in product(pts,pts[::7],pts[::11],pts[::13]):
        if sum(x for x,y in roots)<Q(73,20):continue
        num=prod((1-x)**2+y*y for x,y in roots)
        den=prod((1-x/2)**2+y*y/4 for x,y in roots)
        assert den>0 and num<=Q(196,729)**2*den;quartic+=1
    assert quartic>0
    total=weights+balances+relative+deficits+quartic
    print(f'PASS: {weights} consolidated eleven-factor weights; {balances} nonvacuous balance checks; {relative} two-sided relative weight bounds; {deficits} strong deficit checks; {quartic} strong complex quartic ratios (total {total})')
    return total

def revision85_checks():
    from itertools import product
    from random import Random
    ceiling=order=phase=alignment=drop=0
    for p in range(1,19):
        for n in range(p+1,p+4):
            for t in range(5):
                m=n+t
                for k in range(1,p+1):
                    for l in range(k,p+1):
                        A=m*m-k*k;B=m*m-l*l
                        X=d(p,k,m)*d(p,l,n);Y=d(p,k,n)*d(p,l,m)
                        C=X*(n*n-l*l);E=Y*(n*n-k*k)
                        assert A*(E-C)==(l*l-k*k)*E;ceiling+=1
                        assert A*(n*n-l*l)*(X-Y)==(m*m-n*n)*(l*l-k*k)*Y;order+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def conj(a):return (a[0],-a[1])
    one=(Q(1),Q(0));half=(Q(1,2),Q(0))
    vs=[]
    for i,j in product(range(1,81),range(-60,61)):
        v=(Q(i,100),Q(j,100));r2=sq(v)
        if r2<Q(1,49) or v[0]**2<Q(25,36)*r2:continue
        assert 100*sq(add(one,v))<=324*sq(add(half,v));phase+=1
        if r2<=Q(64,625):vs.append(v)
    assert vs
    rng=Random(85)
    # Generate aligned quartics with real total reciprocal sum but generally
    # nonreal coefficients, without assuming conjugate symmetry.
    for i in range(4000):
        q=Q(rng.randrange(-15,16),16)
        e=((1-q*q)/(1+q*q),2*q/(1+q*q));assert sq(e)==1
        v=vs[rng.randrange(len(vs))];u=mul(e,v)
        y=[Q(rng.randrange(-7,8),40) for _ in range(3)];y.append(-sum(y))
        roots=[(Q(rng.randrange(36,41),40),j) for j in y]
        if any(sq(a)>1 for a in roots) or sum(a[0] for a in roots)<Q(73,20):continue
        R=[mul(conj(e),a) for a in roots];s=tuple(map(sum,zip(*R)))
        S=sum(a[0] for a in roots)
        assert mul(e,s)==(S,0) and mul(u,s)==scale(v,S);alignment+=1
        def ev(z):
            f=one
            for a in R:f=mul(f,add(one,mul(a,z)))
            return mul(mul(z,sub(z,u)),f)
        a=ev(scale(e,-1));b=ev(scale(e,Q(-1,2)))
        assert sq(b)>0 and sq(a)<=Q(392,405)**2*sq(b);drop+=1
    assert alignment==drop and drop>100
    total=ceiling+order+phase+alignment+drop
    print(f'PASS: {ceiling} relative ceiling gap identities; {order} relative order gap identities; {phase} phase cone ratios; {alignment} rotated alignment identities; {drop} full polynomial radial drops (total {total})')
    return total

def revision86_checks():
    from itertools import product
    from random import Random
    gaps=bounds=normalized=budget=quartic=full=0
    for p in range(1,19):
        for n in range(p+1,p+5):
            for t in range(6):
                m=n+t
                J=prod(Q(n+p+j+1,n-p+j) for j in range(t))
                for jet in ([int(k==i) for k in range(1,p+1)] for i in range(1,p+1)):
                    B=sum(d(p,k,m)*jet[k-1] for k in range(1,p+1))
                    A=sum((m*m-k*k)*d(p,k,m)*jet[k-1] for k in range(1,p+1))
                    A0=sum((n*n-k*k)*d(p,k,n)*jet[k-1] for k in range(1,p+1))
                    E=m*m*B-A
                    assert E==sum(k*k*d(p,k,m)*jet[k-1] for k in range(1,p+1));gaps+=1
                    assert B<=E<=p*p*B;bounds+=1
                    assert A==J*A0 and (m*m-p*p)*E<=p*p*A;normalized+=1
    for x,y,z,w in product(range(11),repeat=4):
        assert 16*x*y*z*w<=(x*x+y*y+z*z+w*w)**2;budget+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    one=(Q(1),Q(0));rng=Random(86)
    for i in range(8000):
        q=Q(rng.randrange(-15,16),16);e=((1-q*q)/(1+q*q),2*q/(1+q*q));ec=(e[0],-e[1])
        ys=[Q(rng.randrange(-7,8),40) for _ in range(3)];ys.append(-sum(ys))
        zs=[(Q(rng.randrange(36,41),40),y) for y in ys]
        if any(sq(a)>1 for a in zs) or sum(a[0] for a in zs)<Q(73,20):continue
        R=[mul(ec,a) for a in zs];z=scale(e,-1);v=one
        for a in R:v=mul(v,add(one,mul(a,z)))
        assert sq(v)<=Q(49,1600)**2;quartic+=1
        u=mul(e,(Q(rng.randrange(15,33),100),Q(rng.randrange(-8,9),100)))
        assert sq(u)>=Q(1,49)
        P=mul(mul(z,add(z,scale(u,-1))),v)
        assert sq(P)<=Q(49,200)**2*sq(u);full+=1
    assert quartic==full and full>100
    total=gaps+bounds+normalized+budget+quartic+full
    print(f'PASS: {gaps} exact majorant gaps; {bounds} quadratic gap bounds; {normalized} normalized gap comparisons; {budget} four-square product certificates; {quartic} absolute quartic bounds; {full} absolute full polynomial bounds (total {total})')
    return total

def revision87_checks():
    from random import Random
    gaps=orders=majorants=scalars=centered=third=band=0
    for p in range(1,19):
        for n in range(p+1,p+5):
            for t in range(7):
                m=n+t
                J=prod(Q(n+p+j+1,n-p+j) for j in range(t))
                bs=[Q((3*k+n+t)%11,7) for k in range(1,p+1)]
                B0=B1=0
                for k in range(1,p+1):
                    a,b=d(p,k,n),d(p,k,m)
                    assert J*n*n*a-m*m*b==k*k*(J*a-b);gaps+=1
                    assert m*m*b<=J*n*n*a;orders+=1
                    B0+=a*bs[k-1];B1+=b*bs[k-1]
                assert m*m*B1<=J*n*n*B0;majorants+=1
    for i in range(57):
        s=Q(i,20)
        for j in range(21):
            r=Q(j,20)
            for t in (max(Q(0),1-r*s),max(Q(0),1-r*s)+Q(1,10)):
                assert s*s<=8 and 1<=r*s+t
                assert s*(5+3*t)/8+r*(16-s*s)/8<=6*r+4*t;scalars+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    zero=(Q(0),Q(0));one=(Q(1),Q(0));rng=Random(87)
    for j in range(12000):
        z=[(Q(rng.randrange(4,20),20),Q(rng.randrange(-12,13),20)) for _ in range(4)]
        if any(sq(a)>1 for a in z):continue
        s=zero;e2=zero
        for i,a in enumerate(z):
            s=add(s,a)
            for b in z[i+1:]:e2=add(e2,mul(a,b))
        assert sq(sub(e2,scale(mul(s,s),Q(3,8))))<=(16-sq(s))**2/64;centered+=1
        if sq(s)>8:continue
        u=(Q(rng.randrange(-4,21),40),Q(rng.randrange(-10,11),40))
        r2,t2=sq(u),sq(sub(one,mul(u,s)))
        lhs=sq(sub(s,mul(u,e2)))
        gap=lhs-36*r2-16*t2
        assert gap<=0 or gap*gap<=48**2*r2*t2;third+=1
        if sq(s)>Q(12,5)**2:band+=1
    assert band>100
    total=gaps+orders+majorants+scalars+centered+third
    print(f'PASS: {gaps} quadratic weight gap identities; {orders} normalized weight orders; {majorants} majorant orders; {scalars} scalar exclusion certificates; {centered} adaptive second moments; {third} complex third-row comparisons ({band} in the new moment band; total {total})')
    return total

def revision88_checks():
    from random import Random
    recurrences=growth=expansions=scalar=complex_checks=violations=0
    for p in range(1,15):
        for n in range(p+1,p+4):
            bs=[Q((3*k+n)%9,7) for k in range(1,p+1)]
            a=[d(p,k,n)*bs[k-1] for k in range(1,p+1)]
            for t in range(5):
                m=n+t
                J=prod(Q(n+p+j+1,n-p+j) for j in range(t))
                b=[d(p,k,m)*bs[k-1] for k in range(1,p+1)]
                M=[sum(k**(2*r)*b[k-1] for k in range(1,p+1)) for r in range(8)]
                A=[sum(k**(2*r)*(m*m-k*k)*b[k-1] for k in range(1,p+1)) for r in range(7)]
                E=0
                for r in range(7):
                    assert m*m*M[r]-M[r+1]==A[r];recurrences+=1
                    assert A[r]==J*sum(k**(2*r)*(n*n-k*k)*a[k-1] for k in range(1,p+1));growth+=1
                    E=m*m*E+A[r]
                    assert m**(2*(r+1))*M[0]==E+M[r+1];expansions+=1
                    assert 0<=M[r+1]<=p**(2*(r+1))*M[0]
    for i in range(81):
        s=Q(i,20)
        for j in range(31):
            r=Q(j,40)
            for k in range(26):
                t=Q(k,25)
                if 6*r+4*t < s*(5+3*t)/8+r*(16-s*s)/8:
                    assert r<Q(5,12) and t<1-Q(12,5)*r
                scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    zero=(Q(0),Q(0));one=(Q(1),Q(0));rng=Random(88)
    for j in range(6500):
        z=[(Q(rng.randrange(26,41),40),Q(rng.randrange(-10,11),40)) for _ in range(4)]
        if any(sq(a)>1 for a in z):continue
        s=zero;e2=zero
        for i,a in enumerate(z):
            s=add(s,a)
            for b in z[i+1:]:e2=add(e2,mul(a,b))
        u=(Q(rng.randrange(7,19),40),Q(rng.randrange(-5,6),40))
        r2,t2=sq(u),sq(sub(one,mul(u,s)))
        lhs=sq(sub(s,mul(u,e2)))
        gap=lhs-36*r2-16*t2
        if gap>0 and gap*gap>48**2*r2*t2:
            assert r2<Q(5,12)**2
            h=1-t2-Q(144,25)*r2
            assert h>0 and h*h>4*Q(144,25)*r2*t2
            violations+=1
        complex_checks+=1
    assert violations>100
    total=recurrences+growth+expansions+scalar+complex_checks
    print(f'PASS: {recurrences} even moment recurrences; {growth} adjusted moment growth identities; {expansions} finite expansions; {scalar} scalar phase checks; {complex_checks} complex third-row phase checks ({violations} nonvacuous; total {total})')
    return total

def revision89_checks():
    from random import Random
    from math import isqrt
    moment=expansion=adjusted=scalar=complex_checks=violations=0
    for p in range(1,16):
        for n in range(p+1,p+4):
            for t in range(4):
                m=n+t
                J=prod(Q(n+p+j+1,n-p+j) for j in range(t))
                for bs in ([Q((3*k+n)%9,7) for k in range(1,p+1)], [Q(k==1) for k in range(1,p+1)], [Q(k==p) for k in range(1,p+1)]):
                    weights=[d(p,k,m)*bs[k-1] for k in range(1,p+1)]
                    B=sum(weights);A=J*sum((n*n-k*k)*d(p,k,n)*bs[k-1] for k in range(1,p+1));E=0
                    for r in range(7):
                        M=sum(k**(2*r)*weights[k-1] for k in range(1,p+1))
                        assert B<=M<=p**(2*r)*B;moment+=1
                        assert m**(2*r)*B-E==M and B<=m**(2*r)*B-E<=p**(2*r)*B;expansion+=1
                        assert (m*m-p*p)*M<=p**(2*r)*A;adjusted+=1
                        E=m*m*E+sum(k**(2*r)*(m*m-k*k)*weights[k-1] for k in range(1,p+1))
    for i in range(81):
        s=Q(i,20)
        for j in range(31):
            r=Q(j,40)
            for k in range(26):
                t=Q(k,25)
                if 1<=r*s+t and 6*r+4*t < s*(5+3*t)/8+r*(16-s*s)/8:
                    assert 2*(4-s)*t<r*(s*s-8)
                    assert 2*(4-s)<r*(8*s-s*s-8)
                    assert (32+s*s)*r+(32-3*s)*t<5*s
                scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def sqrt_interval(x):
        q=10**9
        k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0));rng=Random(89)
    for j in range(6500):
        z=[(Q(rng.randrange(26,41),40),Q(rng.randrange(-10,11),40)) for _ in range(4)]
        if any(sq(a)>1 for a in z):continue
        s=zero;e2=zero
        for i,a in enumerate(z):
            s=add(s,a)
            for b in z[i+1:]:e2=add(e2,mul(a,b))
        u=(Q(rng.randrange(7,19),40),Q(rng.randrange(-5,6),40))
        s2,r2,t2=sq(s),sq(u),sq(sub(one,mul(u,s)))
        lhs=sq(sub(s,mul(u,e2)));gap=lhs-36*r2-16*t2
        if gap>0 and gap*gap>48**2*r2*t2:
            sl,sh=sqrt_interval(s2);rl,rh=sqrt_interval(r2);tl,th=sqrt_interval(t2)
            assert s2>8 and 2*(4-sl)*th<rl*(s2-8)
            assert 8*sl-s2-8>0 and 2*(4-sl)<rl*(8*sl-s2-8)
            assert (32+s2)*rh+(32-3*sl)*th<5*sl
            violations+=1
        complex_checks+=1
    assert violations>100
    total=moment+expansion+adjusted+scalar+complex_checks
    print(f'PASS: {moment} moment endpoint bounds; {expansion} finite remainder bounds; {adjusted} adjusted remainder bounds; {scalar} scalar tradeoff checks; {complex_checks} complex tradeoff checks ({violations} nonvacuous; total {total})')
    return total

def revision90_checks():
    from random import Random
    from math import isqrt
    variance=logconvex=phase=scalar=complex_checks=violations=excluded=0
    for p in range(1,13):
        for n in range(p+1,p+4):
            for t in range(3):
                m=n+t
                for bs in ([Q((3*k+n)%9,7) for k in range(1,p+1)], [Q(k==1) for k in range(1,p+1)], [Q(k==p) for k in range(1,p+1)], [Q(0)]*p):
                    w=[(m*m-k*k)*d(p,k,m)*bs[k-1] for k in range(1,p+1)]
                    for r in range(5):
                        v=[k**(2*r)*w[k-1] for k in range(1,p+1)]
                        A=sum(v);B=sum(k*k*v[k-1] for k in range(1,p+1));C=sum(k**4*v[k-1] for k in range(1,p+1))
                        assert sum(v[i-1]*v[j-1]*(i*i-j*j)**2 for i in range(1,p+1) for j in range(1,p+1))==2*(A*C-B*B);variance+=1
                        assert B*B<=A*C;logconvex+=1
                        if sum(a>0 for a in v)<=1:assert B*B==A*C
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def sqrt_interval(x):
        q=10**10;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0));eight=(Q(8),Q(0));rng=Random(90)
    for i in range(-20,41):
        for j in range(-20,21):
            z=(Q(i,20),Q(j,20))
            assert sq(sub(eight,scale(z,3)))==40+24*sq(sub(one,z))-15*sq(z);phase+=1
    for i in range(57,81):
        S=Q(i,20)
        for j in range(1,24):
            r=Q(j,50)
            for k in range(26):
                T=Q(k,50)
                if abs(1-r*S)<=T<=1+r*S:
                    old=(32+S*S)*r+(32-3*S)*T<5*S
                    new=((32+S*S)*r+32*T)**2<S*S*(40+24*T*T-15*r*r*S*S)
                    if new:assert old
                    if old and not new:excluded+=1
                    scalar+=1
    for j in range(7000):
        z=[(Q(rng.randrange(26,41),40),Q(rng.randrange(-10,11),40)) for _ in range(4)]
        if any(sq(a)>1 for a in z):continue
        s=zero;e2=zero
        for i,a in enumerate(z):
            s=add(s,a)
            for b in z[i+1:]:e2=add(e2,mul(a,b))
        u=(Q(rng.randrange(7,19),40),Q(rng.randrange(-5,6),40));us=mul(u,s)
        s2,r2,t2=sq(s),sq(u),sq(sub(one,us))
        assert sq(sub(eight,scale(us,3)))==40+24*t2-15*r2*s2
        lhs=sq(sub(s,mul(u,e2)));gap=lhs-36*r2-16*t2
        if gap>0 and gap*gap>48**2*r2*t2:
            rl,rh=sqrt_interval(r2);tl,th=sqrt_interval(t2)
            assert ((32+s2)*rh+32*th)**2<s2*(40+24*t2-15*r2*s2)
            violations+=1
        complex_checks+=1
    assert violations>100 and excluded>0
    total=variance+logconvex+phase+scalar+complex_checks
    print(f'PASS: {variance} weighted variance identities; {logconvex} adjusted log-convexity checks; {phase} squared multiplier identities; {scalar} feasible scalar phase comparisons ({excluded} additional exclusions); {complex_checks} complex phase comparisons ({violations} nonvacuous; total {total})')
    return total

def revision91_checks():
    from random import Random
    from math import isqrt
    sandwich=expansion=growth=scalar=complex_checks=violations=0
    for p in range(1,13):
        for n in range(p+1,p+4):
            for t in range(3):
                m=n+t
                J=prod(Q(n+i+p+1,n+i-p) for i in range(t))
                for bs in ([Q((3*k+n)%9,7) for k in range(1,p+1)], [Q(k==1) for k in range(1,p+1)], [Q(k==p) for k in range(1,p+1)], [Q(0)]*p):
                    w=[d(p,k,m)*bs[k-1] for k in range(1,p+1)]
                    v=[d(p,k,n)*bs[k-1] for k in range(1,p+1)]
                    B=sum(w); E=Q(0)
                    for R in range(6):
                        M=sum(k**(2*R)*w[k-1] for k in range(1,p+1))
                        A=sum(k**(2*R)*(m*m-k*k)*w[k-1] for k in range(1,p+1))
                        A0=sum(k**(2*R)*(n*n-k*k)*v[k-1] for k in range(1,p+1))
                        assert (m*m-p*p)*M<=A<=(m*m-1)*M; sandwich+=1
                        tail=m**(2*R)*B-E
                        assert tail==M and (m*m-p*p)*tail<=A<=(m*m-1)*tail; expansion+=1
                        assert (m*m-p*p)*M<=J*A0<=(m*m-1)*M and A==J*A0; growth+=1
                        if bs==[Q(k==1) for k in range(1,p+1)]:assert A==(m*m-1)*M
                        if bs==[Q(k==p) for k in range(1,p+1)]:assert A==(m*m-p*p)*M
                        E=m*m*E+A
    for i in range(57,81):
        S=Q(i,20)
        for j in range(1,61):
            r=Q(j,100)
            for k in range(51):
                T=Q(k,50)
                if T<abs(1-r*S) or T>1+r*S:continue
                if (32+S*S)*r+(32-3*S)*T<5*S:
                    assert r*(32+32*S-2*S*S)<32+2*S
                    assert 8*r*r<1
                scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def sqrt_interval(x):
        q=10**10;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0));rng=Random(91)
    for j in range(6000):
        z=[(Q(rng.randrange(26,41),40),Q(rng.randrange(-10,11),40)) for _ in range(4)]
        if any(sq(a)>1 for a in z):continue
        s=zero;e2=zero
        for i,a in enumerate(z):
            s=add(s,a)
            for b in z[i+1:]:e2=add(e2,mul(a,b))
        u=(Q(rng.randrange(1,19),40),Q(rng.randrange(-5,6),40));us=mul(u,s)
        s2,r2,t2=sq(s),sq(u),sq(sub(one,us))
        lhs=sq(sub(s,mul(u,e2)));gap=lhs-36*r2-16*t2
        if gap>0 and gap*gap>48**2*r2*t2:
            sl,sh=sqrt_interval(s2);rl,rh=sqrt_interval(r2)
            assert 8<s2 and 8*r2<1
            assert rh*(32+32*sh-2*s2)<32+2*sl
            violations+=1
        complex_checks+=1
    assert violations>100
    total=sandwich+expansion+growth+scalar+complex_checks
    print(f'PASS: {sandwich} adaptive moment sandwiches; {expansion} adaptive expansion tails; {growth} common-growth tail predictions; {scalar} scalar radius comparisons; {complex_checks} complex radius comparisons ({violations} nonvacuous; total {total})')
    return total

def revision92_checks():
    from random import Random
    from math import isqrt
    moment=variance=consolidation=scalar=complex_checks=violations=improved=0
    for p in range(1,15):
        for n in range(p+1,p+6):
            for bs in ([Q((3*k+n)%11,7) for k in range(1,p+1)], [Q(k==1) for k in range(1,p+1)], [Q(k==p) for k in range(1,p+1)], [Q(0)]*p):
                w=[d(p,k,n)*bs[k-1] for k in range(1,p+1)]
                M=lambda R:sum(k**(2*R)*w[k-1] for k in range(1,p+1))
                A=lambda R:sum(k**(2*R)*(n*n-k*k)*w[k-1] for k in range(1,p+1))
                B=M(0);E=Q(0)
                for R in range(7):
                    m,m1,m2=M(R),M(R+1),M(R+2);a,a1=A(R),A(R+1)
                    assert m1*m1<=m*m2;moment+=1
                    assert m*(n*n*a-a1)-a*a==m*m2-m1*m1>=0;variance+=1
                    tail=n**(2*R)*B-E
                    assert tail==m and B<=tail<=p**(2*R)*B and (n*n-p*p)*tail<=a<=(n*n-1)*tail and a*a<=tail*(n*n*a-a1);consolidation+=1
                    E=n*n*E+a
    for i in range(57,81):
        S=Q(i,20)
        for j in range(1,81):
            r=Q(j,200)
            if 8*r*r>=1:continue
            for k in range(51):
                T=Q(k,50)
                if T<abs(1-r*S) or T>1+r*S:continue
                old=(32+S*S)*r+(32-3*S)*T<5*S
                new=((32+S*S)*r+32*T)**2<S*S*(40+24*T*T-15*r*r*S*S)
                if new:
                    assert r*(32+32*S+4*S*S)<32+8*S
                if old and r*(32+32*S+4*S*S)>=32+8*S:improved+=1
                scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def sqrt_interval(x):
        q=10**10;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0));rng=Random(92)
    for j in range(20000):
        factors=[(Q(rng.randrange(10 if j<10000 else 16,21),20),Q(rng.randrange(-9 if j<10000 else -4,10 if j<10000 else 5),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero;e2=zero
        for i,a in enumerate(factors):
            s=add(s,a)
            for b in factors[:i]:e2=add(e2,mul(a,b))
        u=(Q(rng.randrange(1,19),40),Q(rng.randrange(-5,6),40));us=mul(u,s)
        s2,r2,t2=sq(s),sq(u),sq(sub(one,us))
        lhs=sq(sub(s,mul(u,e2)));gap=lhs-36*r2-16*t2
        if gap>0 and gap*gap>48**2*r2*t2:
            sl,sh=sqrt_interval(s2);rl,rh=sqrt_interval(r2);tl,th=sqrt_interval(t2)
            assert 8<s2 and 8*r2<1
            assert th<1-12*rh/5
            assert 2*(4-sl)*th<rl*(s2-8)
            assert ((32+s2)*rh+32*th)**2<s2*(40+24*t2-15*r2*s2)
            assert rh*(32+32*sh+4*s2)<32+8*sl
            violations+=1
        complex_checks+=1
    assert violations>100 and improved>0
    total=moment+variance+consolidation+scalar+complex_checks
    print(f'PASS: {moment} original moment log-convexity checks; {variance} variance tail identities; {consolidation} consolidated remainder checks; {scalar} scalar phase-radius comparisons ({improved} additional exclusions); {complex_checks} complex promotion checks ({violations} nonvacuous; total {total})')
    return total

def revision93_checks():
    """Actual Goodman (2,3) row; R87--R92 six-weight tests are auxiliary only."""
    from random import Random
    from math import isqrt
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4) and (d(2,1,4),d(2,2,4))==(16,10)
    factors=[Q(1),Q(1),Q(1),Q(-1,5)];u=Q(5,14)
    s=sum(factors);e2=sum(a*b for i,a in enumerate(factors) for b in factors[:i])
    assert 6<s*s<=8 and abs(s-u*e2)>w1*abs(u)+w2*abs(1-u*s)
    assert abs(s-u*e2)<=6*abs(u)+4*abs(1-u*s) and 8*u*u>1
    scalar=nonv=0
    for i in range(81):
        S=Q(i,20)
        for j in range(1,61):
            r=Q(j,120)
            for k in range(31):
                T=Q(k,30)
                if T<abs(1-r*S) or T>1+r*S:continue
                upper=S*(5+3*T)/8+r*(16-S*S)/8
                bad=w1*r+w2*T<upper
                if S*S<=6:assert not bad
                if bad:
                    assert S*S>6 and r<Q(1,2) and T<1-2*r
                    assert 2*(4-S)*T<r*(S*S-6)
                    assert 2*(4-S)<r*(8*S-S*S-6)
                    assert (24+S*S)*r+(32-3*S)*T<5*S
                    assert r*(24+32*S-2*S*S)<32+2*S and 6*r*r<1
                    nonv+=1
                if ((24+S*S)*r+32*T)**2<S*S*(40+24*T*T-15*r*r*S*S) and S*S>6 and 6*r*r<1:
                    assert r*(24+32*S+4*S*S)<32+8*S
                scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**12;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0));rng=Random(93)
    complex_checks=violations=between=0
    for j in range(18000):
        factors=[(Q(rng.randrange(6 if j<8000 else 15,21),20),Q(rng.randrange(-8 if j<8000 else -4,9 if j<8000 else 5),20)) for _ in range(4)]
        if j>=16000:
            factors=[(Q(rng.randrange(18,21),20),Q(rng.randrange(-2,3),20)) for _ in range(3)]+[(Q(rng.randrange(-6,1),20),Q(rng.randrange(-2,3),20))]
        if any(sq(x)>1 for x in factors):continue
        s=zero;e2=zero
        for i,a in enumerate(factors):
            s=add(s,a)
            for b in factors[:i]:e2=add(e2,mul(a,b))
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-5,6),40)) if j<16000 else (s[0]/sq(s),-s[1]/sq(s))
        us=mul(u,s)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        assert poly[1]==scale(u,-1) and poly[2]==sub(one,us) and poly[3]==sub(s,mul(u,e2))
        S2,r2,T2=sq(s),sq(poly[1]),sq(poly[2]);lhs=sq(poly[3]);gap=lhs-w1*w1*r2-w2*w2*T2
        if gap>0 and gap*gap>(2*w1*w2)**2*r2*T2:
            sl,sh=interval(S2);rl,rh=interval(r2);tl,th=interval(T2)
            assert 6<S2 and 6*r2<1 and rh<Q(1,2)
            assert th<1-2*rh
            assert 2*(4-sl)*th<rl*(S2-6)
            assert 2*(4-sl)<rl*(8*sl-S2-6)
            assert (24+S2)*rh+(32-3*sl)*th<5*sl
            assert rh*(24+32*sh-2*S2)<32+2*sl
            assert ((24+S2)*rh+32*th)**2<S2*(40+24*T2-15*r2*S2)
            assert rh*(24+32*sh+4*S2)<32+8*sl
            violations+=1
            if S2<=8:between+=1
        complex_checks+=1
    assert nonv>100 and violations>100 and between>0
    total=2+scalar+complex_checks
    print(f'PASS: 1 actual Goodman weight audit; 1 old-transfer counterexample; {scalar} corrected scalar comparisons ({nonv} nonvacuous); {complex_checks} actual coefficient/phase comparisons ({violations} strict violations; {between} with first moment squared <= 8; total {total})')
    return total

def revision95_checks():
    """R94-certified baseline: actual five-weight row and ordered coefficient blocks."""
    from random import Random
    from math import isqrt
    rng=Random(95)
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4)
    block=ceiling=0
    for p in range(1,25):
        for n in range(p+1,p+5):
            for t in (0,1,3,10):
                m=n+t
                dn={k:d(p,k,n) for k in range(1,p+1)}
                dm={k:d(p,k,m) for k in dn}
                h={k:dn[k]*(n*n-k*k) for k in dn}
                for _ in range(12):
                    cut=rng.randrange(1,p+1)
                    S=[k for k in range(1,cut+1) if rng.randrange(3)]
                    T=[k for k in range(cut,p+1) if rng.randrange(3)]
                    b={k:Q(rng.randrange(9),rng.randrange(1,10)) for k in dn}
                    a=lambda D,U:sum(D[k]*b[k] for k in U)
                    assert a(dn,S)*a(dm,T)<=a(dm,S)*a(dn,T);block+=1
                    assert a(dm,S)*a(h,T)<=a(h,S)*a(dm,T);ceiling+=1
    scalar=exclusions=0
    for i in range(49,81):
        S=Q(i,20)
        for E in (Q(2),Q(5,2),Q(3),Q(7,2),Q(4)):
            if S*S>4*E:continue
            for j in range(1,26):
                r=Q(j,60)
                for T in (abs(1-r*S),abs(1-r*S)+Q(1,20),abs(1-r*S)+Q(1,10)):
                    old=S*(5+3*T)/8+r*(16-S*S)/8
                    new=S*(5+3*T)/8+r*(4*E-S*S)/8
                    rhs=w1*r+w2*T
                    assert new<=old
                    if E+S*S<=10:assert new<=rhs
                    if new>rhs:assert E+S*S>10
                    if old>rhs and new<=rhs:exclusions+=1
                    scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**12;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0))
    moments=polychecks=violations=band=0
    for j in range(18000):
        factors=[(Q(rng.randrange(6 if j<7000 else 14,21),20),Q(rng.randrange(-7 if j<7000 else -4,8 if j<7000 else 5),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero;e2=zero
        for i,a in enumerate(factors):
            s=add(s,a)
            for b in factors[:i]:e2=add(e2,mul(a,b))
        E=sum(sq(a) for a in factors);S2=sq(s)
        budget=(4*E-S2)/8
        assert budget>=0 and sq(sub(e2,scale(mul(s,s),Q(3,8))))<=budget*budget
        moments+=1
        if S2>6 and E+S2<=10:band+=1
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-5,6),40)) if j<14000 else (s[0]/S2,-s[1]/S2)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        assert poly[2]==sub(one,mul(u,s)) and poly[3]==sub(s,mul(u,e2))
        r2,T2,L=sq(poly[1]),sq(poly[2]),sq(poly[3])
        gap=L-w1*w1*r2-w2*w2*T2
        bad=gap>0 and gap*gap>(2*w1*w2)**2*r2*T2
        if bad:assert E+S2>10;violations+=1
        sl,sh=interval(S2);rl,rh=interval(r2);tl,th=interval(T2)
        upper=sh*(5+3*th)/8+rh*budget
        assert L<=upper*upper
        polychecks+=1
    assert exclusions>0 and band>0 and violations>100
    total=1+block+ceiling+scalar+moments+polychecks
    print(f'PASS: 1 actual Goodman weight audit; {block} block orders; {ceiling} adjusted block ceilings; {scalar} scalar energy comparisons ({exclusions} additional exclusions); {moments} energy moment comparisons ({band} newly excluded moment samples); {polychecks} actual polynomial comparisons ({violations} strict violations; total {total})')
    return total

def revision96_checks():
    """Energy-sensitive tradeoffs and denominator-free block shares."""
    from random import Random
    from math import isqrt
    rng=Random(96)
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4)
    share=ceiling=0
    for p in range(1,25):
        for n in range(p+1,p+5):
            for t in (0,1,3,10):
                m=n+t
                dn={k:d(p,k,n) for k in range(1,p+1)}
                dm={k:d(p,k,m) for k in dn}
                h={k:dn[k]*(n*n-k*k) for k in dn}
                for cut in (0,1,p//2,p):
                    for mode in range(3):
                        b={k:Q(0) if mode==0 else Q(rng.randrange(9),rng.randrange(1,10)) for k in dn}
                        S=[k for k in dn if k<=cut and (mode!=2 or rng.randrange(2))]
                        T=[k for k in dn if k>cut and (mode!=2 or rng.randrange(2))]
                        a=lambda D,U:sum(D[k]*b[k] for k in U)
                        x,y,X,Y,A,B=a(dn,S),a(dn,T),a(dm,S),a(dm,T),a(h,S),a(h,T)
                        assert x*(X+Y)<=X*(x+y);share+=1
                        assert X*(A+B)<=A*(X+Y);ceiling+=1
    scalar=nonvacuous=extra=0
    for i in range(45,81):
        S=Q(i,20)
        for E in (Q(2),Q(5,2),Q(3),Q(7,2),Q(4)):
            if S*S>4*E:continue
            for j in range(1,31):
                r=Q(j,70)
                for T in (abs(1-r*S),abs(1-r*S)+Q(1,20),abs(1-r*S)+Q(1,10)):
                    old=S*(5+3*T)/8+r*(16-S*S)/8
                    new=S*(5+3*T)/8+r*(4*E-S*S)/8
                    rhs=w1*r+w2*T
                    if new>rhs:
                        assert 2*(4-S)*T<r*(E+S*S-10)
                        assert 2*(4-S)<r*(E+8*S-S*S-10)
                        assert (40-4*E+S*S)*r+(32-3*S)*T<5*S
                        nonvacuous+=1
                    if old>rhs and new<=rhs:extra+=1
                    scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def sub(a,b):return add(a,scale(b,-1))
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**14;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0))
    polychecks=violations=0
    for j in range(12000):
        factors=[(Q(rng.randrange(6 if j<4000 else 14,21),20),Q(rng.randrange(-7 if j<4000 else -4,8 if j<4000 else 5),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero
        for a in factors:s=add(s,a)
        E=sum(sq(a) for a in factors);S2=sq(s)
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-5,6),40)) if j<9500 else (s[0]/S2,-s[1]/S2)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        r2,T2,L=sq(poly[1]),sq(poly[2]),sq(poly[3])
        gap=L-w1*w1*r2-w2*w2*T2
        bad=gap>0 and gap*gap>(2*w1*w2)**2*r2*T2
        if bad:
            sl,sh=interval(S2);rl,rh=interval(r2);tl,th=interval(T2)
            assert E+S2>10
            assert 2*(4-sl)*th<rl*(E+S2-10)
            assert E+8*sl-S2-10>0
            assert 2*(4-sl)<rl*(E+8*sl-S2-10)
            assert (40-4*E+S2)*rh+(32-3*sl)*th<5*sl
            violations+=1
        polychecks+=1
    assert nonvacuous>0 and extra>0 and violations>100
    total=1+share+ceiling+scalar+polychecks
    print(f'PASS: 1 actual Goodman weight audit; {share} block share orders; {ceiling} share ceilings; {scalar} energy tradeoffs ({nonvacuous} nonvacuous, {extra} additional exclusions); {polychecks} actual polynomial comparisons ({violations} strict violations; total {total})')
    return total

def revision97_checks():
    """Actual-energy squared phase and exact adjusted/original moment odds gap."""
    from random import Random
    from math import isqrt
    rng=Random(97)
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4)
    gaps=orders=later=0
    for p in range(1,21):
        for n in range(p+1,p+5):
            for t in (0,1,3,9):
                m=n+t
                for mode in range(3):
                    b={k: Q(0) if mode==0 else Q(1) if mode==1 and k==p else Q(0) if mode==1 else Q(rng.randrange(9),rng.randrange(1,10)) for k in range(1,p+1)}
                    def moment(n,r,adjusted=False):
                        return sum(k**(2*r)*d(p,k,n)*b[k]*(n*n-k*k if adjusted else 1) for k in b)
                    J=d(p,1,m)*(m*m-1)/(d(p,1,n)*(n*n-1))
                    for r in (0,1,3):
                        M0,M1,M2=(moment(n,r+j) for j in range(3))
                        A0,A1=(moment(n,r+j,True) for j in range(2))
                        assert M1*A0-M0*A1==M0*M2-M1*M1;gaps+=1
                        assert M0*A1<=M1*A0;orders+=1
                        assert J*moment(m,r)*A1<=J*moment(m,r+1)*A0;later+=1
    scalar=extra=0
    for i in range(49,81):
        S=Q(i,20)
        for E in (Q(2),Q(5,2),Q(3),Q(7,2),Q(4)):
            if S*S>4*E:continue
            for j in range(1,32):
                r=Q(j,75)
                for T in (abs(1-r*S),abs(1-r*S)+Q(1,20),abs(1-r*S)+Q(1,10)):
                    if T>1+r*S:continue
                    rhs=S*S*(40+24*T*T-15*r*r*S*S)
                    old=((24+S*S)*r+32*T)**2
                    new=((40-4*E+S*S)*r+32*T)**2
                    assert old<=new
                    if old<rhs<=new:extra+=1
                    scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**14;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0))
    polychecks=violations=0
    for j in range(10000):
        factors=[(Q(rng.randrange(6 if j<3000 else 14,21),20),Q(rng.randrange(-7 if j<3000 else -4,8 if j<3000 else 5),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero
        for a in factors:s=add(s,a)
        E=sum(sq(a) for a in factors);S2=sq(s)
        if S2==0:continue
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-5,6),40)) if j<8000 else (s[0]/S2,-s[1]/S2)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        r2,T2,L=sq(poly[1]),sq(poly[2]),sq(poly[3])
        gap=L-w1*w1*r2-w2*w2*T2
        bad=gap>0 and gap*gap>(2*w1*w2)**2*r2*T2
        if bad:
            _,rh=interval(r2);_,th=interval(T2)
            assert ((40-4*E+S2)*rh+32*th)**2<S2*(40+24*T2-15*r2*S2)
            violations+=1
        polychecks+=1
    assert extra>0 and violations>100
    total=1+gaps+orders+later+scalar+polychecks
    print(f'PASS: 1 actual Goodman weight audit; {gaps} moment odds gap identities; {orders} moment orders; {later} later moment comparisons; {scalar} squared energy comparisons ({extra} additional exclusions); {polychecks} actual polynomial comparisons ({violations} strict violations; total {total})')
    return total

def revision98_checks():
    """Energy radius and bounded-support weighted variance."""
    from random import Random
    from math import isqrt
    rng=Random(98)
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4)
    secants=variances=orders=0; equalities=0
    for p in range(1,21):
        for n in range(p+1,p+5):
            for t in (0,1,3,9):
                m=n+t
                for mode in range(4):
                    b={k: Q(0) if mode==0 else Q(1) if mode==1 and k==p else Q(0) if mode==1 else Q(k) if mode==3 and k in (1,p) else Q(0) if mode==3 else Q(rng.randrange(9),rng.randrange(1,10)) for k in range(1,p+1)}
                    def moment(n,r,adjusted=False):
                        return sum(k**(2*r)*d(p,k,n)*b[k]*(n*n-k*k if adjusted else 1) for k in b)
                    J=d(p,1,m)*(m*m-1)/(d(p,1,n)*(n*n-1))
                    for r in (0,1,3):
                        M0,M1,M2=(moment(n,r+j) for j in range(3))
                        A0,A1=(moment(n,r+j,True) for j in range(2))
                        assert M2<=(1+p*p)*M1-p*p*M0;secants+=1
                        upper=(M1-M0)*(p*p*M0-M1)
                        assert M0*M2-M1*M1<=upper;variances+=1
                        assert M1*A0-M0*A1<=upper;orders+=1
                        if mode in (0,1,3):
                            assert M0*M2-M1*M1==upper;equalities+=1
    scalar=extra=0
    for i in range(49,81):
        S=Q(i,20)
        for E in (Q(2),Q(5,2),Q(3),Q(7,2),Q(4)):
            if S*S>4*E:continue
            for j in range(1,32):
                r=Q(j,75)
                for T in (abs(1-r*S),abs(1-r*S)+Q(1,20),abs(1-r*S)+Q(1,10)):
                    if T>1+r*S:continue
                    rhs=S*S*(40+24*T*T-15*r*r*S*S)
                    old=((24+S*S)*r+32*T)**2
                    new=((40-4*E+S*S)*r+32*T)**2
                    assert old<=new
                    if E+S*S>10 and 6*r*r<1 and new<rhs:
                        assert r*(40-4*E+32*S+4*S*S)<32+8*S
                    if E+S*S>10 and 6*r*r<1 and r*(24+32*S+4*S*S)<32+8*S<=r*(40-4*E+32*S+4*S*S):extra+=1
                    scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**14;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0))
    polychecks=violations=0
    for j in range(10000):
        factors=[(Q(rng.randrange(6 if j<3000 else 14,21),20),Q(rng.randrange(-7 if j<3000 else -4,8 if j<3000 else 5),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero
        for a in factors:s=add(s,a)
        E=sum(sq(a) for a in factors);S2=sq(s)
        if S2==0:continue
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-5,6),40)) if j<8000 else (s[0]/S2,-s[1]/S2)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        r2,T2,L=sq(poly[1]),sq(poly[2]),sq(poly[3])
        gap=L-w1*w1*r2-w2*w2*T2
        bad=gap>0 and gap*gap>(2*w1*w2)**2*r2*T2
        if bad:
            _,rh=interval(r2);_,th=interval(T2)
            sl,sh=interval(S2)
            assert rh*(40-4*E+32*sh+4*S2)<32+8*sl
            violations+=1
        polychecks+=1
    assert extra>0 and violations>100
    total=1+secants+variances+orders+equalities+scalar+polychecks
    print(f'PASS: 1 actual Goodman weight audit; {secants} moment secant bounds; {variances} variance upper bounds; {orders} odds gap upper bounds; {equalities} endpoint equalities; {scalar} scalar radius comparisons ({extra} additional radius exclusions); {polychecks} actual polynomial comparisons ({violations} strict violations; total {total})')
    return total

def revision99_checks():
    """Energy phase projection and target cross means."""
    from random import Random
    from math import isqrt
    rng=Random(99)
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4)
    identities=orders=equalities=0
    for p in range(1,19):
        for n in range(p+1,p+4):
            for t in (0,1,3,9):
                m=n+t
                for mode in range(4):
                    b={k: Q(0) if mode==0 else Q(1) if mode==1 and k==p else Q(0) if mode==1 else Q(k) if mode==3 and k in (1,p) else Q(0) if mode==3 else Q(rng.randrange(9),rng.randrange(1,10)) for k in range(1,p+1)}
                    for r in (0,1,3):
                        w={k:k**(2*r)*d(p,k,n)*b[k] for k in b}
                        v={k:k**(2*r)*d(p,k,m)*b[k] for k in b}
                        W,V=sum(w.values()),sum(v.values())
                        Wx,Vx=sum(k*k*w[k] for k in b),sum(k*k*v[k] for k in b)
                        terms=[(i*i-j*j)*(w[i]*v[j]-v[i]*w[j]) for i in b for j in b if i<j]
                        assert all(z>=0 for z in terms)
                        assert sum(terms)==Wx*V-W*Vx;identities+=1
                        assert W*Vx<=Wx*V;orders+=1
                        if mode in (0,1) or t==0:
                            assert W*Vx==Wx*V;equalities+=1
    scalar=extra=0
    for i in range(49,81):
        S=Q(i,20)
        for E in (Q(2),Q(5,2),Q(3),Q(7,2),Q(4)):
            if S*S>4*E:continue
            for j in range(1,32):
                r=Q(j,75)
                for T in (abs(1-r*S),abs(1-r*S)+Q(1,20),abs(1-r*S)+Q(1,10)):
                    if T>1+r*S:continue
                    alpha=(14-E)/5
                    x=(1+r*r*S*S-T*T)/2
                    if 6*r*r<1 and (40-4*E+S*S)*r+(32-3*S)*T<5*S:
                        assert T<1-alpha*r
                        assert 10*(14-E)*r+(25*S*S-(14-E)**2)*r*r<50*x
                    if E+S*S>10 and 6*r*r<1 and T<1-2*r and T>=1-alpha*r:extra+=1
                    scalar+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**14;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0))
    polychecks=violations=0
    for j in range(10000):
        factors=[(Q(rng.randrange(6 if j<3000 else 14,21),20),Q(rng.randrange(-7 if j<3000 else -4,8 if j<3000 else 5),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero
        for a in factors:s=add(s,a)
        E=sum(sq(a) for a in factors);S2=sq(s)
        if S2==0:continue
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-5,6),40)) if j<8000 else (s[0]/S2,-s[1]/S2)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        r2,T2,L=sq(poly[1]),sq(poly[2]),sq(poly[3])
        gap=L-w1*w1*r2-w2*w2*T2
        bad=gap>0 and gap*gap>(2*w1*w2)**2*r2*T2
        if bad:
            _,rh=interval(r2);_,th=interval(T2)
            alpha=(14-E)/5
            assert th<1-alpha*rh
            x=mul(u,s)[0]
            assert 10*(14-E)*rh+(25*S2-(14-E)**2)*r2<50*x
            violations+=1
        polychecks+=1
    assert extra>0 and violations>100
    total=1+identities+orders+equalities+scalar+polychecks
    print(f'PASS: 1 actual Goodman weight audit; {identities} cross mean identities; {orders} target moment orders; {equalities} equality cases; {scalar} scalar phase/projection comparisons ({extra} additional disk exclusions); {polychecks} actual polynomial comparisons ({violations} strict violations; total {total})')
    return total

def revision100_checks():
    """Exact bridge-variance transport and cancellation-sensitive sextic restrictions."""
    from random import Random
    from math import isqrt, prod
    rng=Random(100)
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4)
    steps=transports=gaps=variance=equalities=0
    for p in range(1,19):
        for n in range(p+1,p+4):
            for t in (0,1,3,9):
                m=n+t;J=prod(Q(n+i+p+1,n+i-p) for i in range(t))
                for mode in range(4):
                    b={k: Q(0) if mode==0 else Q(1) if mode==1 and k==p else Q(0) if mode==1 else Q(k) if mode==3 and k in (1,p) else Q(0) if mode==3 else Q(rng.randrange(9),rng.randrange(1,10)) for k in range(1,p+1)}
                    for r in (0,1,3):
                        W=[sum(k**(2*j)*d(p,k,n)*b[k] for k in b) for j in (r,r+1)]
                        V=[sum(k**(2*j)*d(p,k,m)*b[k] for k in b) for j in (r,r+1)]
                        H=[sum(k**(2*j)*d(p,k,n)*b[k]/(m*m-k*k) for k in b) for j in (r,r+1,r+2)]
                        for j in (0,1):
                            assert m*m*H[j]-H[j+1]==W[j];steps+=1
                            assert J*(n*n*H[j]-H[j+1])==V[j];transports+=1
                        var=H[0]*H[2]-H[1]**2
                        assert var>=0;variance+=1
                        gap=W[1]*V[0]-W[0]*V[1]
                        assert gap==J*(m*m-n*n)*var;gaps+=1
                        if t==0 or mode in (0,1):
                            assert gap==0;equalities+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def sub(a,b):return (a[0]-b[0],a[1]-b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**14;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0))
    energies=polychecks=violations=extra_moment=extra_phase=0
    for j in range(14000):
        factors=[(Q(rng.randrange(3 if j<5000 else 12,21),20),Q(rng.randrange(-13 if j<5000 else -7,14 if j<5000 else 8),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero;K=zero
        for a in factors:s=add(s,a)
        for i in range(4):
            for k in range(i+1,4):
                diff=sub(factors[i],factors[k]);K=add(K,mul(diff,diff))
        E=sum(sq(a) for a in factors);S2=sq(s);K2=sq(K)
        assert 4*E-S2>=0 and K2<=(4*E-S2)**2;energies+=1
        if S2==0:continue
        kl,kh=interval(K2)
        if E+S2>10 and 5*S2+kh<=40:extra_moment+=1
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-8,9),40)) if j<11000 else (s[0]/S2,-s[1]/S2)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        r2,T2,L=sq(poly[1]),sq(poly[2]),sq(poly[3]);rl,rh=interval(r2);tl,th=interval(T2)
        rhs=S2*(40+24*T2-15*r2*S2)
        old=40-4*E+S2
        if (old*rh+32*th)**2<rhs and ((40-kh)*rl+32*tl)**2>=rhs:extra_phase+=1
        gap=L-w1*w1*r2-w2*w2*T2
        bad=gap>0 and gap*gap>(2*w1*w2)**2*r2*T2
        if bad:
            assert 5*S2+kl>40
            assert ((40-kl)*rh+32*th)**2<rhs
            violations+=1
        polychecks+=1
    assert extra_moment>0 and extra_phase>0 and violations>100
    total=1+steps+transports+gaps+variance+equalities+energies+polychecks
    print(f'PASS: 1 actual Goodman weight audit; {steps} bridge recurrences; {transports} bridge transports; {gaps} exact transport gaps; {variance} bridge variance checks; {equalities} equality cases; {energies} coherent energy comparisons ({extra_moment} additional moment exclusions); {polychecks} actual polynomial comparisons ({violations} strict violations; {extra_phase} additional squared phase exclusions; total {total})')
    return total

def revision101_checks():
    """Sharp bridge variance upper bounds and coherent radius restrictions."""
    from random import Random
    from math import isqrt, prod
    rng=Random(101)
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4)
    steps=transports=gaps=variance=equalities=0
    upper=transport_upper=endpoint=0
    for p in range(1,19):
        for n in range(p+1,p+4):
            for t in (0,1,3,9):
                m=n+t;J=prod(Q(n+i+p+1,n+i-p) for i in range(t))
                for mode in range(4):
                    b={k: Q(0) if mode==0 else Q(1) if mode==1 and k==p else Q(0) if mode==1 else Q(k) if mode==3 and k in (1,p) else Q(0) if mode==3 else Q(rng.randrange(9),rng.randrange(1,10)) for k in range(1,p+1)}
                    for r in (0,1,3):
                        W=[sum(k**(2*j)*d(p,k,n)*b[k] for k in b) for j in (r,r+1)]
                        V=[sum(k**(2*j)*d(p,k,m)*b[k] for k in b) for j in (r,r+1)]
                        H=[sum(k**(2*j)*d(p,k,n)*b[k]/(m*m-k*k) for k in b) for j in (r,r+1,r+2)]
                        for j in (0,1):
                            assert m*m*H[j]-H[j+1]==W[j];steps+=1
                            assert J*(n*n*H[j]-H[j+1])==V[j];transports+=1
                        var=H[0]*H[2]-H[1]**2
                        assert var>=0;variance+=1
                        gap=W[1]*V[0]-W[0]*V[1]
                        assert gap==J*(m*m-n*n)*var;gaps+=1
                        cap=(H[1]-H[0])*(p*p*H[0]-H[1])
                        assert 0<=var<=cap;upper+=1
                        assert 0<=gap<=J*(m*m-n*n)*cap;transport_upper+=1
                        if mode in (0,1,3):
                            assert var==cap;endpoint+=1
                        if t==0 or mode in (0,1):
                            assert gap==0;equalities+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def sub(a,b):return (a[0]-b[0],a[1]-b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**14;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0))
    energies=polychecks=violations=extra_moment=extra_phase=extra_radius=0
    for j in range(14000):
        factors=[(Q(rng.randrange(3 if j<5000 else 12,21),20),Q(rng.randrange(-13 if j<5000 else -7,14 if j<5000 else 8),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero;K=zero
        for a in factors:s=add(s,a)
        for i in range(4):
            for k in range(i+1,4):
                diff=sub(factors[i],factors[k]);K=add(K,mul(diff,diff))
        E=sum(sq(a) for a in factors);S2=sq(s);K2=sq(K)
        assert 4*E-S2>=0 and K2<=(4*E-S2)**2;energies+=1
        if S2==0:continue
        kl,kh=interval(K2)
        if E+S2>10 and 5*S2+kh<=40:extra_moment+=1
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-8,9),40)) if j<11000 else (s[0]/S2,-s[1]/S2)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        r2,T2,L=sq(poly[1]),sq(poly[2]),sq(poly[3]);rl,rh=interval(r2);tl,th=interval(T2)
        rhs=S2*(40+24*T2-15*r2*S2)
        old=40-4*E+S2
        if (old*rh+32*th)**2<rhs and ((40-kh)*rl+32*tl)**2>=rhs:extra_phase+=1
        gap=L-w1*w1*r2-w2*w2*T2
        bad=gap>0 and gap*gap>(2*w1*w2)**2*r2*T2
        sl,sh=interval(S2)
        if rh*(40-4*E+32*sh+4*S2)<32+8*sl and rl*(40-kh+32*sl+3*S2)>=32+8*sh:
            extra_radius+=1
        if bad:
            assert rh*(40-kl+32*sh+3*S2)<32+8*sl
            assert 5*S2+kl>40
            assert ((40-kl)*rh+32*th)**2<rhs
            violations+=1
        polychecks+=1
    assert violations>100 and extra_radius>0
    total=1+steps+transports+gaps+variance+equalities+upper+transport_upper+endpoint+energies+polychecks
    print(f'PASS: 1 actual Goodman weight audit; {steps} bridge recurrences; {transports} bridge transports; {gaps} exact transport gaps; {variance} bridge variance checks; {equalities} zero-gap equalities; {upper} sharp bridge upper bounds; {transport_upper} transport upper bounds; {endpoint} endpoint equalities; {energies} coherent energy comparisons; {polychecks} actual polynomial radius comparisons ({violations} strict violations; {extra_radius} additional radius exclusions; total {total})')
    return total

def revision102_checks():
    """Consolidated coherent phase and transport certificates."""
    from random import Random
    from math import isqrt, prod
    rng=Random(102)
    w1,w2=d(2,1,3),d(2,2,3)
    assert (w1,w2)==(5,4)
    steps=transports=gaps=variance=equalities=0
    upper=transport_upper=endpoint=uniform=uniform_transport=0
    for p in range(1,19):
        for n in range(p+1,p+4):
            for t in (0,1,3,9):
                m=n+t;J=prod(Q(n+i+p+1,n+i-p) for i in range(t))
                for mode in range(4):
                    b={k: Q(0) if mode==0 else Q(1) if mode==1 and k==p else Q(0) if mode==1 else Q(k) if mode==3 and k in (1,p) else Q(0) if mode==3 else Q(rng.randrange(9),rng.randrange(1,10)) for k in range(1,p+1)}
                    for r in (0,1,3):
                        W=[sum(k**(2*j)*d(p,k,n)*b[k] for k in b) for j in (r,r+1)]
                        V=[sum(k**(2*j)*d(p,k,m)*b[k] for k in b) for j in (r,r+1)]
                        H=[sum(k**(2*j)*d(p,k,n)*b[k]/(m*m-k*k) for k in b) for j in (r,r+1,r+2)]
                        for j in (0,1):
                            assert m*m*H[j]-H[j+1]==W[j];steps+=1
                            assert J*(n*n*H[j]-H[j+1])==V[j];transports+=1
                        var=H[0]*H[2]-H[1]**2
                        assert var>=0;variance+=1
                        gap=W[1]*V[0]-W[0]*V[1]
                        assert gap==J*(m*m-n*n)*var;gaps+=1
                        cap=(H[1]-H[0])*(p*p*H[0]-H[1])
                        assert 0<=var<=cap;upper+=1
                        assert 0<=gap<=J*(m*m-n*n)*cap;transport_upper+=1
                        assert 4*var<=((p*p-1)*H[0])**2;uniform+=1
                        assert 4*gap<=J*(m*m-n*n)*((p*p-1)*H[0])**2;uniform_transport+=1
                        if mode in (0,1,3):
                            assert var==cap;endpoint+=1
                        if t==0 or mode in (0,1):
                            assert gap==0;equalities+=1
    def add(a,b):return (a[0]+b[0],a[1]+b[1])
    def sub(a,b):return (a[0]-b[0],a[1]-b[1])
    def scale(a,c):return (a[0]*c,a[1]*c)
    def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sq(a):return a[0]**2+a[1]**2
    def interval(x):
        q=10**14;k=isqrt(x.numerator*q*q//x.denominator)
        return Q(k,q),Q(k,q) if Q(k*k,q*q)==x else Q(k+1,q)
    zero=(Q(0),Q(0));one=(Q(1),Q(0))
    energies=polychecks=violations=extra_moment=extra_phase=extra_radius=extra_disk=0
    for j in range(14000):
        factors=[(Q(rng.randrange(3 if j<5000 else 12,21),20),Q(rng.randrange(-13 if j<5000 else -7,14 if j<5000 else 8),20)) for _ in range(4)]
        if any(sq(x)>1 for x in factors):continue
        s=zero;K=zero
        for a in factors:s=add(s,a)
        for i in range(4):
            for k in range(i+1,4):
                diff=sub(factors[i],factors[k]);K=add(K,mul(diff,diff))
        E=sum(sq(a) for a in factors);S2=sq(s);K2=sq(K)
        assert 4*E-S2>=0 and K2<=(4*E-S2)**2;energies+=1
        if S2==0:continue
        kl,kh=interval(K2)
        if E+S2>10 and 5*S2+kh<=40:extra_moment+=1
        u=(Q(rng.randrange(1,22),40),Q(rng.randrange(-8,9),40)) if j<11000 else (s[0]/S2,-s[1]/S2)
        poly=[zero,scale(u,-1),one]
        for f in factors:
            nxt=[zero]*(len(poly)+1)
            for i,c in enumerate(poly):
                nxt[i]=add(nxt[i],c);nxt[i+1]=add(nxt[i+1],mul(c,f))
            poly=nxt
        r2,T2,L=sq(poly[1]),sq(poly[2]),sq(poly[3]);rl,rh=interval(r2);tl,th=interval(T2)
        rhs=S2*(40+24*T2-15*r2*S2)
        old=40-4*E+S2
        if (old*rh+32*th)**2<rhs and ((40-kh)*rl+32*tl)**2>=rhs:extra_phase+=1
        gap=L-w1*w1*r2-w2*w2*T2
        bad=gap>0 and gap*gap>(2*w1*w2)**2*r2*T2
        sl,sh=interval(S2)
        if rh*(40-4*E+32*sh+4*S2)<32+8*sl and rl*(40-kh+32*sl+3*S2)>=32+8*sh:
            extra_radius+=1
        Ul,Uh=(S2+kl)/4,(S2+kh)/4
        if th<1-(14-E)*rh/5 and tl>=1-(14-Uh)*rl/5:extra_disk+=1
        if bad:
            assert 2*(4-sl)*th<rl*(Ul+S2-10)
            assert 2*(4-sl)<rl*(Ul+8*sl-S2-10)
            assert (40-4*Ul+S2)*rh+(32-3*sl)*th<5*sl
            assert 6*r2<1
            assert th<1-(14-Ul)*rh/5
            x=mul(u,s)[0]
            assert 10*(14-Ul)*rh+(25*S2-(14-Uh)**2)*r2<50*x
            assert rh*(40-kl+32*sh+3*S2)<32+8*sl
            assert 5*S2+kl>40
            assert ((40-kl)*rh+32*th)**2<rhs
            violations+=1
        polychecks+=1
    assert violations>100 and extra_radius>0
    total=1+steps+transports+gaps+variance+equalities+upper+transport_upper+endpoint+uniform+uniform_transport+energies+polychecks
    print(f'PASS: 1 actual Goodman weight audit; {steps} bridge recurrences; {transports} bridge transports; {gaps} exact transport gaps; {variance} bridge variance checks; {equalities} zero-gap equalities; {upper} sharp bridge upper bounds; {transport_upper} transport upper bounds; {endpoint} endpoint equalities; {uniform} uniform variance caps; {uniform_transport} uniform transport caps; {energies} coherent energy comparisons; {polychecks} actual polynomial radius comparisons ({violations} strict violations; {extra_radius} additional radius exclusions; {extra_disk} additional phase disk exclusions; total {total})')
    return total

if __name__=='__main__':
    run()
    revision3_checks()
    revision5_checks()
    revision6_checks()
    revision7_checks()
    revision8_checks()
    revision9_checks()
    revision10_checks()
    revision11_checks()
    revision12_checks()
    revision13_checks()
    revision14_checks()
    revision15_checks()
    revision16_checks()
    revision17_checks()
    revision18_checks()
    revision19_checks()
    revision20_checks()
    revision21_checks()
    revision22_checks()
    revision23_checks()
    revision24_checks()
    revision25_checks()
    revision26_checks()
    revision27_checks()
    revision28_checks()
    revision29_checks()
    revision30_checks()
    revision31_checks()
    revision32_checks()
    revision33_checks()
    revision34_checks()
    revision35_checks()
    revision36_checks()
    revision37_checks()
    revision38_checks()
    revision39_checks()
    revision40_checks()
    revision41_checks()
    revision42_checks()
    revision43_checks()
    revision44_checks()
    revision45_checks()
    revision46_checks()
    revision47_checks()
    revision48_checks()
    revision49_checks()
    revision50_checks()
    revision51_checks()
    revision52_checks()
    revision53_checks()
    revision54_checks()
    revision55_checks()
    revision56_checks()
    revision57_checks()
    revision58_checks()
    revision59_checks()
    revision60_checks()
    revision61_checks()
    revision62_checks()
    revision63_checks()
    revision64_checks()
    revision65_checks()
    revision67_checks()
    revision68_checks()
    revision69_checks()
    revision70_checks()
    revision71_checks()
    revision72_checks()
    revision73_checks()
    revision74_checks()
    revision76_checks()
    revision77_checks()
    revision78_checks()
    revision79_checks()
    revision80_checks()
    revision81_checks()
    revision82_checks()
    revision85_checks()
    revision86_checks()
    revision87_checks()
    revision88_checks()
    revision89_checks()
    revision90_checks()
    revision91_checks()
    revision92_checks()
    revision93_checks()
    revision95_checks()
    revision96_checks()
    revision97_checks()
    revision98_checks()
    revision99_checks()
    revision100_checks()
    revision101_checks()
    revision102_checks()
