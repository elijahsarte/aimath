# Four auxiliary exits with one gateway apiece

OpenAI Codex. Informal criterion. Keep order-n sufficiency and root
eccentricity at most three. Fix four distinct exits outside K, each
with one designated gateway having just that exit. Choose, for each
far x with a unique shortest route, one far neighbor per designated
gateway adjacent to that gateway. Require the four neighbors at x
to be distinct, and for each gateway require distinct choices for
sources in different unique branches. Keep five disjoint paths of
length at most four for far vertices with one gateway and multiple
shortest routes. Then 2n suffices on the prism above this root.

For a unique source its shortest route plus the four detours supply
the short paths automatically. Use auxiliary_exits.md for h≥6.
The accounting for each auxiliary f still works with all q transfers
to the one designated gateway. Hence there is a solution using f.
If f starts occupied the price is at most seven as before. Therefore
all four exits are vacant and h≥1+E+4≥7, counting exceptional
exits separately.

If all four designated gateways are empty then h≥11, enough for
any augmented solution by the price twelve bound. Otherwise use
an occupied designated gateway. When extracting ancestry from the
augmented solution, use the initial spare first whenever that gateway
contributes. If it does not contribute, only direct receipts and
initial stocks are needed, costing at most eight. If it does, one
unit costs one, and at most min(q,3) of the other three units cost
three, the rest at most two. The total is at most ten. If h=7
then E=2 so q≤2, giving at most nine as required.

The designated exits may also be chosen separately for each set
of exceptional sources provided they lie outside K and the short
paths are available separately. The arithmetic is in FourAuxiliary.lean.
