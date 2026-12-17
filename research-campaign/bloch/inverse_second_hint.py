"""OpenAI Codex. Symmetrize the second angular derivative discovery."""
from inverse_slope_hint import search,score


def pair(p):
    rho,t,w,*rows=p
    result=[rho,t,0,w,0]
    for x,y,a,b in zip(rows[::4],rows[1::4],rows[2::4],rows[3::4]):
        result.extend([x,y,a,b,x,-y,a,-b])
    return result


def generate():
    p=[.964,.829,-.173,.795,.15,-.09,.165,.69,.30,.065,.166,.45,.41,.155,.075]
    for add in ([],[.09,.64,.007,-.002],[.10,.775,.002,-.001]):
        value,p=search(p+add,n=2800,step=.008,degree=2,convert=pair)
        print(value,[round(x*10**6) for x in pair(p)],flush=True)


if __name__=='__main__':
    generate()
