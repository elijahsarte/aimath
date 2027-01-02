# A single additional root, including the bivalent case

**Informal theorem with rational endpoint checks.** Suppose f is
analytic and at most p-valent on the unit disk, p≥2, and vanishes
to order p−1 at zero. If it has another zero a with

    57/(100p) ≤ |a| ≤ 23/25,

then all sufficiently late Goodman inequalities hold strictly.
The lower radius decreases with p. For p=2 the interval is
[.285,.92]. This improves the d=1 part of annulus.md.

## Preserve the first square

Use shifted.md at w=0, repeating the origin p−1 times as in
annulus.md. Assume T>0 and use its distinguished rotation.
Put r=|a|, Y=bₚ/c, y=|Y|. The first two coefficients are

    b_{p−1}=−ac,    Y=1−r²−ap l₁.

Write t=|1−2pa| and K=|1−a|². In completing squares as in
annulus.md retain the first negative square. Since
a(p h₁+conj(a))=1−2pa−Y, this yields

    T/|c| ≤ K (1−r²)^{-1/(2p)} exp(−(t−y)²/(2pr²)).

By the multiplier limit the desired comparison is with y+λr,
where λ=2(p−1). Now

    (y+λr) exp((t−y)²/(2pr²))
        ≥ y+λr+λ(t−y)²/(2pr)
        ≥ t+λr−pr/(2λ)
        ≥ t+(2p−5/2)r.

The second inequality completes a real square. It remains to show

    K (1−r²)^{-1/4} < t+(2p−5/2)r.

At fixed r the expression K=1−1/(2p)−(2p−1)r²+t²/(2p)
is convex in t. Since 2pr≥1.14, it suffices to check the
endpoints 2pr±1.

## Endpoints

At t=2pr+1 the desired inequality follows from

    (1+r)² (1−r²)^{-1/4} < 1+(11/2)r.

The left side is convex as the product of two nonnegative,
increasing convex functions. There is equality at zero and
strict inequality at 23/25 by raising to the fourth power.

At t=2pr−1 use (1−r)² (1−r²)^{-1/4}≤(1−r)/(1+r).
For 0≤r≤.285 the required upper bound (4p−5/2)r−1 is at
least 1.28−(5/2)r by pr≥.57. The convex function (1−r)/(1+r)
lies strictly below this line at both endpoints. For r≥.285,
(4p−5/2)r−1 is at least (11/2)r−1. This equals the previous
line at .285 and increases while the fraction decreases.

Run python3 -B research-campaign/goldman/one_root.py for the
rational comparisons. The analytic result has no Lean proof.
For a near zero the endpoint t=|1−2pa| can fall on the other
side of the absolute value, where the argument loses strictness.
For a close to the unit circle the all-higher-squares bound
diverges. Neither limit is settled here.
