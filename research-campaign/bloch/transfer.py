"""Exact threshold transfer conditional on the inherited revision 56 shifted gate."""
from shifted import s, Q, THRESHOLD, read, curvature


def transfer():
    assert __debug__ and THRESHOLD==s.THRESHOLD==Q(".4485705")
    assert s.TARGET==Q(".4486") and s.GRID==64
    rows=read("shifted_circle52.json")["records"]
    assert [r["i"] for r in rows]==list(range(256))
    weights=[Q(r["lambda"]) for r in rows]
    assert min(weights)>=0 and max(weights)<2660
    assert 0<curvature()<Q("34.156")
    margin=(s.curvature()-curvature())/(8*s.GRID**2)
    threshold=Q(".44857098")
    bound=s.TARGET+margin-max(weights)*(threshold-THRESHOLD)
    assert bound>Q(".44859228")
    print("threshold",threshold,"shifted lower bound",bound)

if __name__=="__main__":
    transfer()
