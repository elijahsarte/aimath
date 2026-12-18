# Ordinary incidence totals against a fixed exceptional column

OpenAI Codex. Informal necessary condition using the corner and
projected Gram tests. For each exceptional column j, use Yⱼₖ=tⱼZₖⱼ
on ordinary rows. The numbers of positive Y entries on leaves
and degree-three rows are determined by the two ordinary class
sums in corner_gram.md. Write these positive counts as a and b.

Group the five exceptional rows by equal label and degree, indexed
by h. In the saved neighbor list each ordinary row k specifies
the vector of its incidences to those groups. Encode it as

    mₖ = Σₕ 9ʰ · (number of neighbors of k in group h).

Each type has at most two vertices of degrees at most four, so
even the total group incidences fit one digit. Among the ordinary
rows with positive Y entry the total of these codes must be
attainable by choosing a leaf codes and b degree-three codes.
Compute each class's exact subset sums by cardinality and add the
two sets. This step uses the actual saved lists of ordinary rows.

For a candidate p column from the adjacency test write h(i)
for the group of exceptional row i. Put gᵢ=sᵢ 9^h(i) and let rᵢ
be the number of ordinary neighbors required there. The above
selected sum must equal

    − Σ_{sᵢ<0} gᵢ rᵢ + Σᵢ gᵢ (Sᵢⱼ + pᵢⱼ).

Indeed qᵢⱼ=Sᵢⱼ+pᵢⱼ counts the selected neighbors when sᵢ is
positive and the unselected neighbors otherwise. Require one
attainable sum for each j at the same signed corner and opposite
induced graph. Also require the centered Gram comparison, the
opposite graphical split and opposite domain restrictions from
isolated_filter.py. This relaxation need not choose consistent
positive row subsets across different columns. It also does
not require the prior simultaneous adjacency solution.

Run python3 -B stub_audit.py for 600 direct subset comparisons
and 1,000 signed code controls. Run python3 -B corner_stubs.py
for all lists.

The full independent replay leaves 16,505 of 16,540 lists at
profile 9, and 3,853 of 3,871 at profile 14. Run with --compare
to retest the rejected lists against the prior leaf restrictions.
At profile 9 there are 19 rejections outside the earlier 69
(including the one projected Gram rejection). At profile 14
all 18 rejections are outside the earlier 374 isolated-sign
exclusions. In this comparison the profile 9 leaf test is
sufficient since isolated_leaves.py only adds restrictions and
its previous retained count equaled the leaf count at that
profile. Consequently the intersections have sizes 16,452 and
3,479 before requiring common witnesses.
