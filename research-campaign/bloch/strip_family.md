# Seven disjoint pairs detected by their first variations

Use strip_certs.md with the same reflected geometry and analytic
assumptions. Horizontal strips are the connected components reached
by crossing only nonhorizontal sides. Their interiors are either
disjoint or identical. Two different signed variation values
therefore certify different strips, even when their heights agree.
This avoids testing near-coincidences of far-out tile centers.

The two-sided test in strip_family.py uses the previous lower
estimate and its upper counterpart with 2π>6.28318. It gives
the following outward enclosures for minus the variation multiplied
by 10⁶, with the same word convention.

| Word | Lower | Upper |
| --- | ---: | ---: |
| 12 | 318.075 | 318.178 |
| 202 | 139.144 | 139.206 |
| 0101 | 50.654 | 50.707 |
| 021 | 39.851 | 39.870 |
| 1020 | 21.318 | 21.329 |
| 1201 | 9.030 | 9.036 |
| 2120 | 8.245 | 8.251 |

Each word has its entire horizontal chain away from the central
triangle. Indeed the finite and infinite checks of strip_certs.md
give |z|>.65 at every tile, whereas the central tile has z=0.
Their mirrors also avoid the central triangle and give the opposite
nonzero variations. The resulting fourteen strips are distinct.
The four faces in the central star have zero signs by the strip
and reflection argument there.

The exact sum of the seven lower bounds exceeds .000586. Thus after
antisymmetric pairing and three rotations the magnitude exceeds
.003516. Apply t=.000826. The matrix checks in strip_family.py give
two- and three-active charges 1.5012 and 3.00001 and shape 1.125002.
The inherited adaptive and corrected orbit estimates give the same
comparison with the upward charge adjustments of strip_certs.md.
This yields conditional upper **.471860967955**. The proof is informal
and the arithmetic checks use exact Python. Run python3 -B
research-campaign/bloch/strip_family.py. No new Lean claim.
