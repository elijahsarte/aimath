"""OpenAI Codex. Upper support on the coefficient of z^3 in a normalized Bloch derivative."""
from fractions import Fraction as Q
import json
from pathlib import Path
from math import cos, sin

FILE=Path(__file__).with_suffix('.json')
D=10**14
N=90


def proposal(lines):
    out=[]
    for line in lines:
        r,theta,a,b,w=map(float,line.split())
        factor=1-1e-12
        k=round(r*100)
        z=factor*(k/100)**3
        out.append([k,int(z*cos(theta)*D),int(z*sin(theta)*D),
                   int(a*factor*D),int(b*factor*D),round(w*D)])
    return out


def verify(rows):
    assert __debug__ and rows
    total=Q(0)
    coefficient=[0]*(N+1)
    for row in rows:
        assert all(type(x) is int for x in row)
        k,x,y,a,b,m=row
        r=Q(k,100)
        assert 0<r<1 and x*x+y*y<=D*D*r**6 and a*a+b*b<=D*D and m>=0
        w=Q(m,D)
        v=r**3
        tail=Q(34,25)*v**(N+1)*((3*N+5)/(1-v)+3*v/(1-v)**2)
        total+=w*(1/(1-r*r)-Q(a,D)+tail)
        for j in range(1,N+1):
            a,b=a*x-b*y,b*x+a*y
            coefficient[j]+=m*a
    first=Q(coefficient[1],D**3)
    assert first>0
    loss=sum(Q(abs(coefficient[j]),D**(j+2))*Q(34,25)*(3*j+2) for j in range(2,N+1))
    cap=(total+loss)/first
    print('rows',len(rows),'first',float(first),'total',float(total),'loss',float(loss),
          'upper ceiling x10^12',-(-cap*10**12//1),flush=True)
    return cap


def run():
    assert __debug__
    assert verify(json.loads(FILE.read_text()))<=Q('3.288068115464')<Q('3.2888')


if __name__=='__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument('--generate',type=Path,help='new path for optional numerical proposal')
    output=parser.parse_args().generate
    if output is None:
        run()
    else:
        from tempfile import TemporaryDirectory
        from subprocess import run as execute,check_output
        with TemporaryDirectory() as d:
            exe=d+'/hint'
            src=str(FILE.with_name('coefficient_three_hint.cpp'))
            execute(['g++','-std=c++17','-O3',src,'-o',exe],check=True)
            rows=proposal(check_output([exe],text=True).splitlines())
            assert verify(rows)<Q('3.2888')
            with output.open('x') as f:
                json.dump(rows,f,separators=(',',':'))
                f.write('\n')
