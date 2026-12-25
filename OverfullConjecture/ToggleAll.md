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

Round up after dividing by two to get j. The last maximum takes two
evaluations. On [0,r] clip floor((q+C+1)/2) to the interval. On [r,w]
clip floor((q+C)/2). These maximize the respective integral quadratics
by completing the square. Thus the number of arithmetic operations is
independent of the block sizes.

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
The two-evaluation optimization is derived above and tested in Python.
Graph realizability and the unrestricted conjecture remain open.

From this directory with LEAN_PATH set to the project directory run

    lean -o OverfullConjecture/ToggleBalance.olean OverfullConjecture/ToggleBalance.lean
    lean OverfullConjecture/ToggleAll.lean
    python -B toggle_all.py

The script checks all subset sizes and tightness in 5,714 cases,
including C=10^12. In 443 small cases it also independently checks
the rounded optimum and infeasibility one step lower by interval search.
