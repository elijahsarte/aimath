exec(open('.simple35.py').read().split('if __name__==')[0])
for a in (1.44,1.97,1.95,1.98,1.42):
    print(a, LP(a,4,.489,.489,u=.69,n=48,T=T,cuts=cuts),flush=True)
