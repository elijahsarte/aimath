exec(open('.simple35.py').read().split('if __name__==')[0])
for a in (1.97,1.98,1.95,2):
    print(a, LP(a,4,.49,.49,u=.69,n=55,T=T,cuts=cuts),flush=True)
