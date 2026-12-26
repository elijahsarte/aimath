# Sharp additive budget for all cuts with two blocks of size at least four

This extends [ToggleThreshold](ToggleThreshold.md) past the restriction
C ≤ min(w,b). Assume integral C ≥ 2, w,b ≥ 4. Write J = 2j and put

    P(n) = (C+1)n − 2C
    X = P(w),  Y = P(b) + 2 max(0,C−wb),  M = X+Y
    X = qw+r,  0 ≤ r < w.

The least J is the maximum of

    M − 2(w+b) + 2
    M + (w−1)C − w²
    P(b) − C + max_{0 ≤ a ≤ w} [(q+C)a + min(a,r) − a²].

Round up after dividing by two to get j. The last maximum needs just one evaluation. With s=q+C take
k=min(w, ceil(s/2)). In particular the location is independent of r.

## Stability of the maximizing cut

Let F(a)=a(s−a)+min(a,r). The forward difference at i is
s−2i−1 plus the indicator of i<r. For i=k−t to the left (t≥1),
s≥2k−1, so the gain is at least 2(t−1). For i=k+t to the right
(t≥0), s≤2k whenever such a step exists, so the loss is at least
2t. Summation gives

    F(k) − F(a) ≥ d(d−1),    d = |a−k|.

Thus a tie can only occur at a neighbor. Both neighbors cannot tie
since the forward differences decrease by at least two. More generally,
a shore row within L of the maximum must have d(d−1) ≤ L.
For C=3 and w=4 we have
q=2 and r=2. Then k=3 and F(3)=F(2)=8, so the adjacent tie
really occurs.

## Necessity

The pure lower rows force totals at least P(w), P(b). The full lower
row additionally forces their sum to be at least P(w+b)−2wb. Taking
the stronger bound gives M, hence the first two terms by the full
upper rows. For the third term take the largest a inside entries and
all outside entries. Sorted compression at baseline q gives at least
aq+min(a,r) inside, even if the actual inside total exceeds X.
All rows used here have at least four entries.

## Attainment

Balance X and Y separately, using adjacent integers. Both floors are
at least two since (C−1)n ≥ 2C for n ≥ 4. Consequently the full row
maximizes the general requirement. For the shore requirement take all
outside entries. When C ≤ wb the third term then suffices. Otherwise
C ≥ 2w, so (w−a)(C−w−a) ≥ 0 and the full shore dominates.

For the mixed lower row let x,y be sums of a,d picks. If q ≥ C+1−2d,
then x ≥ a(C+1−2d). Also y ≥ d(C+1)−2C since the outside deficits
from C+1 are nonnegative and total at most 2C. Otherwise each omitted
inside weight is at most C+1−2d by integrality. Subtraction from X gives

    x ≥ a(C+1) − 2C + 2d(w−a).

The outside floor is at least C+1−2w by the definition of Y, so adding
y ≥ d(C+1−2w) proves the same lower row. This works even for a+d < 4.

For example w=b=4 and C=17 give X=38 and Y=40. Using both pure
minima would miss the full lower row by two. The full shore forces
J=113, hence j=57.

## Scope and verification

ToggleAll.necessary takes sorted splits and the indicated rows as
hypotheses. ToggleAll.sufficient proves all three inequalities for
arbitrary counts of raised entries in the two balanced blocks.
In ToggleVertex.lean, ToggleAll.stability gives the loss bound,
ToggleAll.budget_iff identifies the exact threshold, and
ToggleAll.rounded_iff gives the least integral j.
The Python checks compare the stability estimate against sorted prefix sums.
Graph realizability and the unrestricted conjecture remain open.

From this directory with LEAN_PATH set to the project directory run

    lean -o OverfullConjecture/ToggleBalance.olean OverfullConjecture/ToggleBalance.lean
    lean -o OverfullConjecture/ToggleAll.olean OverfullConjecture/ToggleAll.lean
    lean OverfullConjecture/ToggleVertex.lean
    python -B toggle_all.py

The script checks all subset sizes and tightness in 5,714 cases,
including C=10^12. In 443 small cases it also independently checks
the rounded optimum and infeasibility one step lower by interval search.

## Exact near-maximizers

For integral loss L >= 0 set T = F(k)-L. The condition F(a) >= T
requires both (2a-s)^2 <= s^2+4(r-T) and
(2a-s-1)^2 <= (s+1)^2-4T. Both radicands are nonnegative since k
qualifies. Integer square roots and intersection with [0,w] give the
exact endpoints in shore_window, including ties and truncated peaks.
