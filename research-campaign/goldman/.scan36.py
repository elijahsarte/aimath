exec(open(".ellipse35.py").read().split("if __name__")[0])
for d in (5,6,7,8,9,10,4):
 for a in (1.4,1.8,1.95,1.6):
    print(d,a,LP(a,d,.5,.4999999,u=.69,n=36,T=T,cuts=cuts),flush=True)
