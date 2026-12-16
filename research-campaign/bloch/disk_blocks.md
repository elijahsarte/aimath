# Closed energy formula for harmonic forcing in a constant tensor disk

OpenAI Codex. Informal theorem independent of the reflected Bloch
bridge. Let T be a real constant symmetric positive matrix with
entries x,b,b,y, determinant one. Set t=(x+y)/2 and β=(x−y)/2+ib.
On the disk |z|<r give area the normalization dA/(2π). Solve

    −div(T∇u)=Σ Re(Γ_n z^n),     u=0 on the boundary.

For a finite sum the exact energy ∫∇u·T∇u is the sum over n of

    r^(2n+4) ( D_n |Γ_n|² + Re( (−β/2)^n Γ_n² ) )
    ────────────────────────────────────────────────
                16 (n+1)² (n+2) D_{n+1}

where D_k=((t+1)/2)^(k+1)−((t−1)/2)^(k+1). In particular n=0
gives r⁴ (Re Γ₀)²/(16t). The same finite sum remains a lower
bound for the energy when higher harmonic forcing modes are
present with a uniformly convergent series on the closed disk.

## Degree orthogonality

Write V_j for (r²−|z|²) times the polynomials of total degree at
most j, and V_{−1}={0}. The operator −div(T∇) maps V_j onto the
polynomials of degree at most j by dimension and injectivity.
Injectivity follows by testing with the polynomial itself. Thus
the solution u_n to a single homogeneous harmonic forcing mode
lies in V_n. The forcing is orthogonal to V_{n−1} by angular
integration. It follows that u_n is energy-orthogonal in the
T metric to every lower-degree solution. For extra forcing modes
one can test the weak problem with the sum of the retained solutions.
The remaining modes pair to zero against that sum and the energy
inequality follows by Cauchy–Schwarz.

## Solving the leading coefficients

Write the homogeneous degree n part of u_n/(r²−|z|²) as

    (n!/4) Σ_{p+q=n} w_p z^p conj(z)^q / ((p+1)! (q+1)!).

The second order operator before the negative sign is
4t ∂_z∂_bar + 2β ∂_z² + 2 conj(β) ∂_bar². Comparing the
coefficient of z^p conj(z)^q and multiplying by p! q!/n! yields

    t w_p + (β/2) w_{p+1} + (conj(β)/2) w_{p−1} = c_p,

with absent indices zero and c_p equal to the sum of Γ_n/2 for
p=n and conj(Γ_n)/2 for p=0. These coincide at n=0. Denote the
matrix by M. Its principal determinants of sizes k satisfy

    D₀=1, D₁=t, D_{k+1}=tD_k−|β|²D_{k−1}/4.

Since t²−|β|²=1, the displayed powers solve this recursion and
are positive. Cofactor expansion gives the two endpoint diagonal
entries of M⁻¹ equal to D_n/D_{n+1}, and entry (0,n) equal to
(−β/2)^n/D_{n+1}.

## Energy

Only the two endpoint monomials contribute to the pairing with
the harmonic forcing. Their prefactor is 1/(4(n+1)), and

    ∫ |z|^(2n)(r²−|z|²) dA/(2π) = r^(2n+4)/(2(n+1)(n+2)).

Hence the energy is r^(2n+4)c* M⁻¹ c divided by 8(n+1)²(n+2).
Substitution gives the claimed formula including the merged endpoint
case. This determines the exact energy without computing any lower
homogeneous coefficients of the polynomial solution.

Run python3 -B disk_blocks.py. The exact test forms the full Cartesian
polynomial system, solves by rational elimination and integrates
monomials. All 108 comparisons agree, covering degrees zero through
eight, three tensors, individual phases and mixed forcings. This
finite check is independent of the derivation, with no Lean claim.
