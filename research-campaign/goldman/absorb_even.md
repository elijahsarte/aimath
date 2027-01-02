# Eliminating all even insertion losses

OpenAI Codex. Informal theorem for complex polynomial lifts
of normalized univalent maps. At n=p+1+h with h≥1 the Goodman
row holds for **p≥100h**. Use falling.md and its conventions.

## A signed Hilbert-space comparison

Use the loss L(X,Y)=1−Re(conj(X)Y) on the complex unit disk.
Let A=Z'₀, D=L(A,A), E_r=L(A,Z'_r), and set

    O=Σ_{r odd} t_r E_r/D,    E=Σ_{r positive even} t_r E_r/D.

Write o,e for the sums without E_r/D, as in falling.md. Take
D>0 as usual. For any 0<u<1,

    L(X,Y) ≤ L(A,X)/(1−u)+L(A,Y)/u.

Indeed write each loss as half the squared distance plus half
the two squared-norm deficits. Apply weighted Cauchy to the two
distance increments and use nonnegativity of the deficits.
In the signed expansion retain both the leading diagonal and its
positive interactions with positive even indices. Take u=o,
X odd and Y positive even. The squared target less squared
column modulus, divided by D, is bounded below by

    1−2O+2E−2eO/(1−o)−2oE/o = 1−2O(1+e/(1−o)).

Thus **only odd interactions with the leading column need estimates**.
This applies for any 0<o<1, including all the ranges here. Plugging
upper bounds into the final expression gives a valid lower bound.

## Direct and Euler parameters

For h=1,2 use earlier theorems. For h≥4 we have p≥400 and use
falling.md's high columns. For h=3 and p≥300 take d≤16 as high.
At p=300 the Euler tail cap at 1/18 is (.214,.75,3.032).
For d=16, 13–15, 12, 9–11, 6–8, 5 respectively take radii
4/75, 1/20, 1/21, 1/24, 1/30, 1/32 and check both comparisons
at the smallest d−1. Smaller d satisfy d≤p/64.

In the other columns take direct radius 1/100. The nonlinear cap
from the universal kernels is (.046,.083,.266), still allowing
the 1.65 envelope at μ<.8. In that regime |Y₀|≤.825^h and
|Y₁|≤.825². The low-μ test .825^h+2o+e<1 suffices, with the
coefficient of the first t₁ lowered from two to 1.7 for h=3.
This follows by bounding each modulus separately and dropping
the even positive terms of the target. For μ≥.8 the direct ratio
has real part ≥1.554, real deficit ≥1.734η and normalized squared
saving ≥1.52η. Thus T≥3η and T≥1.52hηU. The step cap becomes
(1.41,.19,1.72), giving imaginary component ≤.19r·1.41^(r−1)
and real component ≤1.75r·1.5^(r−1) as in falling.md.

## Exceptional paths

Use the consecutive upper bounds p/c in check() in absorb_even.py.
The initial lower bound for s is floor((100/18−1)h)+1 except
at h=3, where s≥14 directly. The singleton fractions are specified
in hundredths as in falling.md. At c=1 use parity_paths.md with
weight 3 and f=.12, costing at most

    3^(.12t) A^((t/10−1)/2),   A=∏_{i=0}^9 (1−(8/9)(2i/(10+i))²).

For c≥2 retain the Markov and binomial moment tests. Where these
fail for small t use the exact cut distribution at the lower
bound j=max((c−1)t,301−t). Indeed j=p+1−s and t=s+r≤d.
The probability of a missing cut decreases with j and singleton
count is increasing in the set of cuts. The dynamic program starts
with a cut at zero. At each i=1,…,t record the cut bit and add
one to the count if both current and previous bits are set.
The unnormalized missing and present weights are t−i and 2j+2i.
These include the mandatory final cut. In all cases the resulting
exceptional probability is bounded by 1/(16t³).

## Final constants

Use falling.md's density bounds L_r and put b=1/f. Young costs
.04δ₁+.46η in the first term. Thus E₁/D≤B whenever B≥1.04b and

    1.52h(B−1)≥1.04(b+.25)+1.72+.46.

The script takes B=1.04b with floors 2 and 1.8 for h=3,4.
For r≥2 let k=1.1L_r. As before,

    E_r/D ≤ k + max(0,1.52h(1−k)+kr+.275
          +1.75r·1.5^(r−1)+.181r²·1.41^(2r−2))/3.

The last term is Young's remainder for .1δ_r, keeping the actual
imaginary envelope. For h≥16 truncate at 300 with the geometric
tail from falling.md since r·1.41^(r−1)≤2^r. The largest resulting
2O(1+e/(1−o)) is below .9.

Run python3 -B absorb_even.py. Rational scalar and exact cut checks
passed. No new Lean theorem or unrestricted p-valent conclusion.
