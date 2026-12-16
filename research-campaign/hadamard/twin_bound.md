# Removing the cloned endpoints from a partial support

Notation as in reverse.md. For a prefix w containing exactly k
of the changes z, put b=−(Gw)ᵥ. Since the changed entries are
binary, b=k+2j where j counts 3-to-−1 changes (also including
attachments). The marked twins u,v satisfy

    (Gw)ᵤ=(Gw)ᵥ=−b,
    (eᵤ+eᵥ)ᵀG(eᵤ+eᵥ)=52.

Consequently y=w+b(eᵤ+eᵥ)/26 still satisfies yᵀz=k while its
energy is Q=wᵀGw−b²/13. Thus f≥Vk²/Q. Every admissible prefix
passes the strict improvement to the earlier bounds

    52(V−20γ)Vk² ≤ 5V(V−D)(13wᵀGw−b²),
    ((V+4e_max)²−DV)(13wᵀGw−b²) ≥ 208γVk²

where e_max is the suffix upper bound on e. If e_max<−V/4
reject outright as in clone_interval.py. Both are necessary
even before assigning the remaining changes.

In the lone-seven domain wᵀGw≤k(20+3k)+8−4j(k−j) because
every opposite-sign pair contributes at most 2 rather than 6
to the cross terms. If the seven pair is not both changed with
equal sign the additive eight can be dropped. In particular

    Q ≤ k(20+3k) + 8 − 4j(k−j) − (k+2j)²/13.

For an all-positive prefix Q is still reduced by k²/13. The
inequalities use simultaneous exchangeability of the two designated
twins only, even if the remaining twin class has been partially
changed.
