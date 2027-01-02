"""OpenAI Codex. Exhaustive small tests of the split prism packet argument."""
from itertools import combinations_with_replacement
from core_tokens import price,bits

def double(rows,spare,exits):
    # Route all pairs to clique sites. Compute maximum inward deliveries.
    def visit(i,a):
        if i==len(rows):
            incoming=sum(v//2 for j,v in enumerate(a) if not exits>>j&1)
            return sum(v//2 for j,v in enumerate(a) if exits>>j&1)+(incoming+
                sum(v%2 for j,v in enumerate(a) if exits>>j&1))//2>=2
        for b in bits(rows[i]):
            j=b.bit_length()-1
            a[j]+=1
            ok=visit(i+1,a)
            a[j]-=1
            if ok:
                return True
        return False
    return visit(0,[spare>>i&1 for i in range(6)])

def check(k,L):
    count=exceptions=0
    for g in range(L):
        h=L-g
        for d in range(1 if g else 2,k+1):
            exits=(1<<d)-1
            for missing in range(min(d,h-1)+1):
                for other in range(min(k-d,h-1-missing)+1):
                    holes=(1<<missing)-1+((1<<other)-1)*(1<<d)
                    spare=((1<<k)-1)^holes
                    # Retain only inclusion-minimal rows for these parameters.
                    rows=[]
                    for x in range(1,1<<k):
                        if x.bit_count()<1+(g==0):
                            continue
                        if not (x&exits) and x.bit_count()+d+g<6:
                            continue
                        if not any(x&y==y for y in rows):
                            rows.append(x)
                    for a in combinations_with_replacement(rows,L+1):
                        count+=1
                        if price(a,spare,exits)>L+2:
                            exceptions+=1
                            assert L<=3 and double(a,spare,exits),(a,spare,exits,L,g)
    return count,exceptions

if __name__=='__main__':
    for L in range(1,7):
        print(L,check(6 if L<=3 else 4,L),flush=True)
