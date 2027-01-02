# Repricing the symmetric contact at 52/125

OpenAI Codex. Retain all analytic hypotheses of inverse_contact_two.md.
The eastern rectangle now passes .452725. Outside it the 828 interior
cells and two western rectangles already pass .452758 under the
same split .45275855. The shifted and Hermite band arguments remain
unchanged. This gives a conditional global comparison .452725.

Use the price for the symmetric triple with first parameter 52/125
and second parameter 117390625/119438384. Starting with the support
list from 167/400 and exchanging support rows three times gave a
price of at least .452763563354 by the exact real projection of
inverse_contact_real.md. The earlier price here was .452690090203.
With all other 27 prices unchanged, the chord test covers the east
on 93 leaves using maximum depth 32. The prior prices leave a
failure near (.39204,.981925) at this threshold. The new sample
still leaves an unresolved box near (.39122,.98217) at .452726.

At .452758 ordinary interpolation on the 991 rounded prices pays
for 803 of the 828 cells. Of the remaining 25, one lies outside
the ordered domain by the shortest-gap test, one passes on two
children, and the rest pass directly using the chord argument.
The two-child cell is [17/40,9/20] × [7/8,9/10]. The seventeen
other exterior panels are covered in the same two rectangles as
before, with ten and one retained leaves.

Run python3 -B inverse_contact_north.py to replay from the original
tables. Exact component tests used the already validated prices with
the new symmetric price recomputed from its support. All contact
bounds apply to minimizing configurations and are never treated
as uniform prices. No new Lean result.
