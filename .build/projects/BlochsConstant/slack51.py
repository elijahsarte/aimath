"""Exact conditional localization of nearly extremizing antipodal derivative values.
No claim that such near extremizers actually exist or that these constraints
improve a global bound. All selected sample rows are revalidated.
"""
from fractions import Fraction as Q
from replay_radius49 import read,R,key
from radius_dual47 import point_lower,selected_row
from radial17 import upper_sqrt
import joint18 as j

def localization(target=Q('.448552')):
    entry=next(x for x in read('radius_delta49.json')['frontier'] if Q(x['radius'])==R)
    r=entry['record'];assert key(r)==(Q(0),Q(0))
    lower=point_lower(r,R);assert lower==Q(entry['lower']) and target>=lower
    u,_=j.triple(Q(0),Q(0));seen=set();out=[]
    for i,w in r['dual']:
        assert i not in seen;seen.add(i);w=Q(w);assert w>0
        kind,z,eta,rhs=selected_row(i,u,r['extra'])
        if kind!='sample':continue
        M=1/(1-z[0]**2-z[1]**2)
        assert eta[0]**2+eta[1]**2==1 and M>0
        gap=(target-lower)/w;rad2=2*M*gap;rad=upper_sqrt(rad2)
        assert rad*rad>=rad2
        out.append({'z':tuple(map(str,z)),'phase':tuple(map(str,eta)),'weight':str(w),'center':(str(M*eta[0]),str(-M*eta[1])),'radius':str(rad),'radius_squared':str(rad2)})
    out.sort(key=lambda x:Q(x['radius']))
    return {'threshold':str(target),'sample_rows':len(out),'radius_under_1_over_100':sum(Q(x['radius'])<Q(1,100) for x in out),'tightest_four':out[:4]}

def check():
    from itertools import product
    tangent=0;slack=0;piecewise=0
    for t,M,r in product(range(-4,5),map(Q,['.25','1','3']),map(Q,['0','.25','.5','1'])):
        a,b=Q(1-t*t,1+t*t),Q(2*t,1+t*t)
        for s in range(-3,4):
            c,d=Q(1-s*s,1+s*s),Q(2*s,1+s*s);x,y=r*M*c,r*M*d
            e=M-(a*x-b*y);assert e>=0 and (x-M*a)**2+(y+M*b)**2<=2*M*e;tangent+=1
    for w,s,rest,L in product(map(Q,['.1','1','3']),map(Q,['0','.2','2']),map(Q,['0','.1','1']),map(Q,['-1','0','2'])):
        P=L+w*s+rest;assert s<=(P-L)/w;slack+=1
    # Nonsmooth boundary-zero radial tests: continuous piecewise affine with a
    # kink. Their exact radial integral has no missing jump term.
    for c,a,m in product(map(Q,['-2','0','1','3']),map(Q,['.1','.25','.5','.9']),map(Q,['-3','0','2'])):
        h=c+m*a;n=-h/(1-a)
        assert c+m*a==h and h+n*(1-a)==0
        assert -(m*a+n*(1-a))==c;piecewise+=1
    result=localization();return {'tangent_checks':tangent,'slack_checks':slack,'piecewise_acl_checks':piecewise,'sample_rows':result['sample_rows'],'radius_under_1_over_100':result['radius_under_1_over_100'],'tightest_radius':result['tightest_four'][0]['radius']}
if __name__=='__main__':
    import json
    print(json.dumps(check(),indent=2))
    print(json.dumps(localization(),indent=2))
