
## Pooling arbitrary groups of star plans

For fixed clique parameters and budgets (m,s), write C(j) for capacity
with budgets (mj,sj). The existing pooling theorem gives C(j) = floor(uj/q)
with 1 <= q <= min(peak, 2r)+1, where r = 2^(k+1). The new
`pooling_batches` result (in the CliquePlan namespace) uses
the same rate for two computations. Write R(x) = ux mod q.

* For group sizes x_i the gain from merging all groups is
  floor(sum R(x_i) / q). Thus separate optimization is lossless exactly
  when the residues sum to less than q. This includes empty groups.
* Attach a fixed group t to each of q consecutive starting sizes.
  Exactly R(t) of those merges earn one extra point, by `carry_window`
  and the existing binary `pooling_carry` bound. Indeed the sum of
  C(j+t)-C(j) over the window is ut, since each unit shift removes
  one term and adds its translate by q, worth u more. Subtract q C(t).
  This works without reducing the fraction.

Consequently the first computation can use observed profitable-offset
counts in place of residues. For example, take n=6, r=2, m=1, s=2.
The rate is 8/5. Groups (1,2,3) have residues (3,1,4), so pooling
recovers one point (9 versus 1+3+4). The result concerns repeated
copies of one budget pair. Different budget ratios can change which
capacity bound is active.

Run `python star_batch_checks.py` for an independent comparison against
the dynamic program over legal row widths, including doubled denominators.
