# Degree ratio 49/100 with sixteen contours

OpenAI Codex. Informal extension of separated_sixteen.md. For
normalized disk univalents g,h, arbitrary complex b, P(0)=0,
deg P≤floor(.49p) and p≥54000 the function P(g)+b h^p satisfies
all Goodman rows, strictly for P nonzero.

Keep the radii, all exterior estimates and the input partition
except that the final interval now runs to .98. This suffices
since q=floor(.49p) and N=q+4 floor(q/4)≤.98p. The exponential
test with prefactor 8064 now uses base .9995 and the larger
threshold in p. The script checks all 32 endpoints, the price
inequality at p=54000 and strict decrease of the adjacent ratio
bound thereafter. It retains all .1-spaced quartic proposals,
replacing the extra knot at 1.97 by one at 1.98. A numerical
trial with the old knot exceeded the allowed weighted modulus
on the .025 contour near A=1.97.

Run python3 -B separated_fortynine.py. The exact strip, disk and
inverse tests used 107 cells and 2632 Bernstein leaves, including
107 on the inverse circle. All analytic steps are as in the
prior argument. No Lean promotion.
