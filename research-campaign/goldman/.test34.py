exec(open('.ang33a.py').read().split("if __name__=='__main__'")[0])
for a in [1.8,1.9,2]:
 print(a,LP(a,4,.485,.485,n=75),flush=True)
