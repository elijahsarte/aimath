exec(open('.simple35.py').read().split('if __name__==')[0])
for a in (1.3,1.1,.9,.7,.6,.5,.4,.3,.2,.1,0):
    print(a, LP(a,4,.49,.49,u=.69,n=20,T=T,cuts=cuts),flush=True)
