exec(open('.ellipse35.py').read().split("if __name__==")[0])
rr[.8]=2.07048
T=tuple(list(T[:2])+[.8]+list(T[2:]))
cuts=(0,.04,.075,.14,.17,.24,.322,.43,.535,.63,.72,.79,.83,.86,.88,.905,.93)
for a in (1.9,1.95,1.8,1.85,2,1.7):
    print(a,LP(a,4,.492,.492,u=.69,n=56,T=T,cuts=cuts),flush=True)
