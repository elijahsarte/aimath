"""Test the two-delivery property on the prism of an eight-vertex base."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from finite_checks import LEMKE, adjacency, prism
from path_profiles import depth


def graph(i):
    return prism(adjacency(8, ((a-1,b-1) for a,b in LEMKE[i])))


def instance(i,r):
    rows = graph(i)
    dist = depth(rows,r)
    return str(r)+'\n'+''.join(str(dist[x])+' '+' '.join(
        str(int(y in rows[x])) for y in range(16))+'\n' for x in range(16))


def replay(rows,r,stock,demand,moves):
    state=list(stock)
    for code in moves:
        u,v=divmod(code,len(rows))
        if u<0 or u>=len(rows) or v not in rows[u] or state[u]<2:
            raise ValueError((stock,code))
        state[u]-=2
        state[v]+=1
    if state[r]<demand:
        raise ValueError((stock,state))


HERE = Path(__file__).resolve().parent
EXPECTED = (
    (6100505, 493432, 5),
    (9236575, 1931438, 114),
    (2895614, 150176, 2),
    (4269560, 288066, 6),
    (4471863, 844341, 7),
    (4269560, 288066, 6),
    (1898764, 64400, 2),
    (4269560, 288066, 6),
    (9673850, 2146894, 65),
    (4338552, 309184, 3),
    (4336752, 309184, 2),
    (4471623, 844341, 4),
    (6321690, 547532, 5),
    (1899480, 64400, 0),
    (4676036, 395850, 2),
    (6321690, 547532, 5),
    (9673850, 2146894, 120),
    (9236575, 1931438, 130),
    (3027989, 194583, 2),
    (4471623, 844341, 15),
    (2896138, 150176, 8),
    (2895614, 150176, 2),
    (2896138, 150176, 8),
    (4471863, 844341, 12),
)


def validate(i,r,census,prices):
    *lines,total = census.splitlines()
    tag,*values = total.split()
    counts = tuple(map(int,values))
    if tag!='total' or counts!=EXPECTED[8*i+r] or counts[2]!=len(lines):
        raise ValueError((i,r,total))
    rows=graph(i)
    if len(set(lines))!=len(lines):
        raise ValueError('Duplicate residual')
    for line,proof in zip(lines,prices.splitlines(),strict=True):
        c=list(map(int,line.split()))
        if (len(c)!=16 or any(x<0 or (x>0 and x%2==0) for x in c)
                or sum((x+1)//2 for x in c)!=17):
            raise ValueError('Invalid odd core')
        price,*plan=map(int,proof.split())
        if not 0<=price<=max(c):
            raise ValueError('Insufficient source')
        replay(rows,r,c,2,plan)
    return counts


def verify():
    with TemporaryDirectory(dir=HERE) as folder:
        search,cost = [Path(folder)/name for name in ('prism_square','prism_price')]
        for path in (search,cost):
            run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',
                 str(HERE/(path.name+'.cpp')),'-o',str(path)],check=True)
        for i in range(3):
            for r in range(8):
                header=instance(i,r)
                census=run([str(search)],text=True,input=header,check=True,capture_output=True).stdout
                lines=census.splitlines()[:-1]
                data=header+str(len(lines))+'\n'+'\n'.join(lines)+'\n'
                prices=run([str(cost)],text=True,input=data,check=True,capture_output=True).stdout
                print(i,r,validate(i,r,census,prices),flush=True)


if __name__=='__main__':
    verify()
