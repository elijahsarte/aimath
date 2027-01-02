# Two symmetric samples near the eastern boundary

OpenAI Codex. Retain the analytic hypotheses and reductions of
inverse_contact_global.md and inverse_contact_five.md, including
S=.45275855 and B=2.17184. Two new balanced samples substantially
improve the eastern comparison for minimizing contacts.

## Nonsymmetric test

At (2/5,19/20) exchange derivative supports while retaining the
free antipodal direction u(19527471/50000000). The exact dual
calculation of inverse_edge_focus.md gives a uniform lower price
.452705932162, up from .452668436141. With the preceding 26
samples (replacing the price at that point), the eastern test
passes .452674 on 59 retained leaves. Combined with the previous
interior and western checks at .452685 this already gives a
conditional global comparison of .452674. See
inverse_contact_offset.py and the stored row. This price alone
does not pay for the displacement of nearby minimizing contacts.

## Symmetric alternative

Use the real coefficient reduction of inverse_contact_real.md.
The new integer support data are in inverse_contact_two.json.
The second coordinate is always (1−3x²)/(x²(3−x²)). After six
rounds of numerical support optimization and a separate exact
replay the lower prices rounded down to trillionths are

| x | Second coordinate | Price |
|---|---|---|
| 167/400 | 12213280000/12608923679 | .452810705051 |
| 209/500 | 29739250000/30852720239 | .452834840411 |

In both cases the final round increased the lower price by more
than .00013. There is no reliance on convergence, or even on
the improvement being monotone. The rational support and
antipodal multipliers at the last step suffice on their own.
Use these two prices together with the previous 26, without the
nonsymmetric replacement. The eastern test passes .45272 with
56 retained leaves at maximum allowed depth 28. At .45273 an
unresolved box remains near (.39370,.98338). The auxiliary
nonsymmetric replacement has no effect on these counts.

## Conditional global comparison

Use the same 991 uniform lower prices as in
inverse_contact_five.md, again rounding down to trillionths.
At .45272 the two western rectangles covering the seventeen
other exterior panels pass on ten and one leaves. Ordinary
interpolation covers 815 of the 828 interior cells. Each of
the other thirteen cells passes without subdivision by the
nearby-node chord test. As before, apply this only to potential
minimizers, never as an input to a uniform price table.

Together with the unchanged shifted and Hermite band checks
this gives the conditional global comparison .45272. Run
python3 -B inverse_contact_two.py for replay from the source
records. The nonsymmetric experiment has its own entry point
inverse_contact_offset.py. Exact Python checks ran in components
with the previously reconstructed price tables. The analytic
argument is informal and there is no new Lean certification.
