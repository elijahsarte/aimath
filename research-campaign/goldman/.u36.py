exec(open(".ellipse35.py").read().split("if __name__")[0])
for a in (1.9,1.5,1.4,1.7,1.95):
 for u in (.62,.64,.66,.68,.69,.70,.72,.74,.76):
    print(u,a,LP(a,4,.493,.493,u=u,n=48,T=T,cuts=cuts),flush=True)
