"""Exact shifted angular minimum test conditional on the normalized derivative envelope."""
from shifted import s, Q, THRESHOLD, read


def constants(i):
    # Each quadrant has monotone imaginary coordinate, hence monotone |z|².
    def square(index):
        _, z=s.geometry(index % (4*s.GRID))
        return z[0]**2+z[1]**2
    q2=max(square(i), square(i+1))
    # Schwarz-Pick at radius b bounds y''+y, coupled to |f'|.
    def cap(b):
        assert q2 < b*b < 1
        k=b/((1-b*b)*(b*b-q2))
        return s.S*s.S*k+1/(4*k*(1-b*b)**2)
    c=min(cap(Q(i,200)) for i in range(146,190))
    # Angular interval length 2 atan((t1−t0)/(1+t1*t0)).
    t=Q(i%s.GRID,s.GRID)
    width=2/(s.GRID*(1+t*(t+Q(1,s.GRID))))
    return c,width


def valid(values, limits, target, threshold):
    assert threshold >= THRESHOLD
    adjusted=[v-l*(threshold-THRESHOLD) for v,l in values]
    for i,(c,width) in enumerate(limits):
        assert c>target and width<1
        a,b=[2*(adjusted[j % len(values)]-target)/(c-target) for j in (i,i+1)]
        # For a global minimum m < target in this interval, the distance
        # to each adjacent sample exceeds the corresponding square root.
        if min(a,b)<0 or max(0,width**2-a-b)**2 > 4*a*b:
            return False
    return True


def shifted_samples():
    data=read("shifted_circle52.json")
    rows=data["records"]
    assert __debug__ and s.GRID==data['grid']==64 and s.A0[0]==0 and s.A0[1]>0
    assert s.S==Q('.59') and THRESHOLD==Q('.4485705')
    assert [r['i'] for r in rows]==list(range(4*s.GRID))
    return [(s.lower(row,data["extra"]),Q(row['lambda'])) for row in rows]


if __name__=="__main__":
    values=shifted_samples()
    limits=[constants(i) for i in range(4*s.GRID)]
    for target in map(Q,['.448565','.44858','.4486']):
        low,high=448570500,448700000
        while high>low+1:
            m=(low+high)//2
            if valid(values,limits,target,Q(m,10**9)):low=m
            else:high=m
        assert valid(values,limits,target,Q(low,10**9))
        print(target, low, flush=True)
