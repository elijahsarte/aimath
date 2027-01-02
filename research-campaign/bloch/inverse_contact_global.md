# Raising the conditional global comparison to .45265

OpenAI Codex. Set L=9053/20000. Retain the analytic reductions of
inverse_disk.md and inverse_clip_global.md, the split S=.45275855,
the offset .02004666 and the support bound of inverse_contact_cap.md.
The 55 shifted pairs and the reflected Hermite band are unchanged.
In the large-antipodal branch it suffices to exclude a minimum m<L
at the maximizing center. The antipodal alternative gives m≥S.
In the other alternative use the canonical balanced triple of
minimizing rays, for which the weighted projection equals m.

## Exterior and interior

Of the 32 exterior panels, 17 have uniform prices above L.
The other 15 lie in [3/10,17/40] × [9/10,1]. Use the 21 focused
prices together with the symmetric sample at x=837/2000 from
inverse_contact_real.md. The test of inverse_contact_chord.md
with B=2.17184 succeeds on 67 retained leaves at depth at most 24.

For the 828 interior cells, begin with the 991 uniform prices after
the .4524 sweep of inverse_clip_global.py. Preserve all increases
between subsequent sweeps. The residual counts at successive levels
are

| Level | First | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| .45245 | 11 | 1 | 1 | 1 |
| .45257412 | 21 | 1 | 1 | 1 |
| .452646 | 35 | 1 | 1 | 1 |
| .45265 | 1 | 1 | 1 | 1 |

Each final residual is R=[17/40,9/20] × [7/8,9/10]. Its ordinary
interpolation floor is below .452412. The lower left corner u
is admissible and has uniform price at least v=.452989885861.
The exact chord test bounds the sum of pairwise weighted squared
half-angle sines by H=distance(R,u), and checks

    (1−((B−v)/(B−L))²)/4 − H > .00002199.

Indeed the floor of the difference in trillionths is 21997614.
The harmonic comparison gives v≤B−(B−m)Z with Z≥√(1−4H).
Consequently m≥L in R as well. Contact comparisons are only
used to eliminate minimizing triples. They supply no uniform
prices to any subsequent bridge or interpolation.

## Verification

Run `python3 -B inverse_contact_global.py` here for the entire
calculation from the node records. Exact Python checks passed in
components using the .4524 table recovered in the previous replay.
The program checks the input and output table fingerprints.
The analytic argument remains informal.

The separate Lean file LowBarrier.lean proves low_barrier,
low_curvature_comparison, low_charge, contact_variance and
contact_price. These cover the negative excursion argument, a
quadratic optimization and the earlier variance method under
their stated hypotheses. The strict Lean 4.37.0-rc1 check reached
all five axiom reports with only propext, Classical.choice and
Quot.sound. It does not verify the chord computation or the
global analytic assumptions.
