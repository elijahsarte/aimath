"""OpenAI Codex. Numerical search for radial projection lower supports."""
from inverse_slope_hint import search
from inverse_second_hint import pair


def generate():
    p=[.924,.789,-.0072,.16,.336,.242,.0136,.501,.391,.034,.015,.378,.602,.002,.0001,
       .71,.228,.002,.013]
    for add in ([],[.665,.372,.002,.002],[.225,.5,.01,.002],[-.18,.43,.01,.002]):
        v,p=search(p+add,n=2200,step=.002,degree=0,convert=pair)
        print(.59-v,[round(x*10**6) for x in pair(p)],flush=True)


if __name__=='__main__':
    generate()
