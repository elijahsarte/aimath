# Intersecting the two local budgets

OpenAI Codex. Informal extension under the assumptions of price_lower.md
for profile 14. Every realization has a single residual graph. Thus
at each vertex the same neighbor set must pass both price_star.md and
price_lower.md for their respective trials. Use the initial upper trial,
with λ=40 since the maximum original degree is four. Take p=1/3 and
then p=1/2 independently for the lower test.

Write Uᵢ and Lᵢ for the two prices normalized to scale m²S², and U,L
for the corresponding budgets. For each p discard sets whose price
alone exceeds either budget. Next apply the reciprocal incidence
and budget deletions of price_star.md for the price xUᵢ+yLᵢ and
budget xU+yL. Use (x,y)=(k,16) for k=0,1,4,16,64,256,1024 and then
(1,0), always retaining the earlier deletions. Every weighted sum
has nonnegative coefficients, so every deletion is necessary.
The allowed sets remain in enumeration order, permitting a linear
merge with the surviving masks after each round.

For p=a/b, multiply the combined constraint by 40·3069 b². The
code asserts the separate integer budgets are below 2⁹⁹ and 2¹¹⁰,
respectively. Thus their weighted sum is below 2¹²⁵. Each difference
m(zᵢ−zⱼ) is below 2³⁸ in magnitude and the original upper residual
below 2³⁶ by assertion. Thus after up to three neighbor terms the
residual magnitude is below 2⁴² and a local upper price below 2⁸⁶.
The centered differences on the lower side are below 2⁴⁰, so local
lower prices are below 2⁹⁸. Even summing over 23 vertices fits signed
128 bits after weighting. Run python3 -B price_joint.py to repeat
the integer checks with floating proposals. No Lean claim.

python3 -B price_joint_audit.py retained all 1,558 small instances
at their simultaneous witness budgets, rejecting 434 after reducing
the rounded upper budget by one. On profile 14 the joint price
propagation alone failed to remove any of the 4,284 representatives
surviving price_lower.py. These tests therefore do not improve
the 2,432-list bound before energy.
