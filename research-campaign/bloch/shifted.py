"""Retune shifted antipodal branch via Schwarz-Pick and cancellation."""
from hybrid import Q, read, THRESHOLD
import shifted56 as s

def curvature():
    q=s.Q0
    b=Q(43,50)
    assert s.S+abs(s.A0[1])<=q<b<1
    M=1/(1-q*q)
    M2=b/((1-b*b)*(b*b-q*q))
    return 4*(M2*s.S**2+M*s.S+q*M+abs(s.C0[1]))

def run():
    assert __debug__ and s.THRESHOLD==THRESHOLD
    data=read("shifted_circle52.json")
    rs=data["records"]
    assert data["grid"]==s.GRID==64
    assert [r["i"] for r in rs]==list(range(256))
    off=curvature()/(8*s.GRID**2)
    print(float(curvature()),float(s.curvature()),flush=True)
    target=Q('.44858')
    values=[(s.lower(r,data["extra"])-off,Q(r["lambda"])) for r in rs]
    assert all(v>target and l>=0 for v,l in values)
    delta=min((v-target)/l for v,l in values if l)
    print(float(delta),float(THRESHOLD+delta))
if __name__=='__main__':
    run()
