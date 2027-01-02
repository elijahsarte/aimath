"""OpenAI Codex. Reprice the antipodal Hermite anchor with sharper projection estimates."""
from inverse_anchor import A,D,Q,Path,json,reprice,interval_lower,fourth_cap
from inverse_projection import bounds,P0
from inverse_slope_disks import verify,THIRTEEN
from inverse_second import bound

P1=Q('.40819')
P2=Q('1.769')


def ceiling():
    assert __debug__ and A==Q(3,40) and D==Q(1,2)
    lo,hi=bounds()
    assert hi-lo<=2*P0 and verify(THIRTEEN)<P1 and bound()<P2
    rows=json.loads(Path(__file__).with_name('inverse_anchor.json').read_text())
    slope=1-sum(rows[0][3])/Q(10**14)
    assert slope==Q(31875060749671,10**14)
    C=2*P0/(1-A**2)**3+P1*A*(4/(1-A**4)+2)+2*P2
    K=fourth_cap(A,D,D)
    def margin(t):
        return reprice(rows,t)[A,D]-A*A*(K*A*A/24+C/8)-t
    t=Q('.453')
    top=t+Q(margin(t)*10**12//slope,10**12)
    assert margin(top)>=0 and margin(top+Q(1,10**12))<0
    g=margin(top)/A**2+C/8
    assert interval_lower(g,g,C,2*D)>=0 and interval_lower(g,Q(0),C,1-D)==0
    print('Hermite band trillionths',top*10**12)
    return top


if __name__=='__main__':
    ceiling()
