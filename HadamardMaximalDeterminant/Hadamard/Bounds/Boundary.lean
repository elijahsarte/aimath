import Init

namespace Hadamard.Boundary

-- With at most two penalty units, entries lie between -1 and 2.
def cost (a : Int) := a*(a-1)/2

def hit (a b c : Int) :=
  if b = 0 ∧ c = 0 then 0 else cost a

def localCheck (a b c : Int) : Prop :=
  cost a + cost b + cost c ≤ 2 →
  6*a*b*c ≤ 2*(a*b+b*c+c*a) + 2*(hit a b c + hit b c a + hit c a b) +
    6*(cost a*cost b + cost b*cost c + cost c*cost a)

theorem sparse_charge (i j k : Fin 4) :
    localCheck (i.val-1 : Int) (j.val-1 : Int) (k.val-1 : Int) := by
  unfold localCheck
  revert i j k
  decide +kernel

private theorem degree_cap (d : Int) (h : (d-1)*(d-2) < 24) : d ≤ 6 := by
  by_cases hd : d ≤ 6
  · exact hd
  have := Int.mul_le_mul (show 6 ≤ d-1 by omega) (show 5 ≤ d-2 by omega)
    (by omega) (by omega)
  omega

private theorem heavy (d : Int) (h : 5 ≤ d) : 12 ≤ (d-1)*(d-2) := by
  exact Int.mul_le_mul (show 4 ≤ d-1 by omega) (show 3 ≤ d-2 by omega)
    (by omega) (by omega)

-- n counts third vertices in the union of the two neighborhoods.
theorem support_cap (d e : Int) (n : Nat)
    (hd : 0 ≤ (d-1)*(d-2)) (he : 0 ≤ (e-1)*(e-2))
    (h : (d-1)*(d-2) + (e-1)*(e-2) < 24)
    (hn : (n : Int) + 2 ≤ d+e+6) : n ≤ 14 := by
  have := degree_cap d (by omega)
  have ec := degree_cap e (by omega)
  by_cases large : 5 ≤ d ∧ 5 ≤ e
  · have a := heavy d large.1
    have b := heavy e large.2
    omega
  omega

def denom (t v p : Nat) :=
  let charge := if t ≤ 2 ∧ v < 68 then 56 else 84
  32*(15+2*t) + 2*v + charge*t + 6*t*(t-1) - 4*p

def passes (t v p : Nat) : Bool :=
  let b := denom t v p
  let r := if t = 0 then 523 else 591
  decide (1000*((15+2*t)^2*(23*r) + (23*v-900)*b) < 426*b*(23*r))

-- P4(426/1000) already suffices.
theorem cutoff :
    24^23 * 143 * (24*1000^4) <
    (2^22*662671875)^2 * 672 *
      (24*1000^4 + 24*1000^3*426 + 12*1000^2*426^2 + 4*1000*426^3 + 426^4) := by
  decide

theorem variance_cap (v : Nat) (h : 1000*(23*v-900) < 426*23*591) :
    v ≤ 290 := by omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem simple (t v : Nat) (ht : t ≤ 4) (lo : 44 ≤ v) (hi : v ≤ 290)
    (h : passes t v 0 = true) : t = 0 ∧ v ≤ 76 := by
  have all : ∀ i : Fin 5, ∀ j : Fin 247,
      passes i.val (44+j.val) 0 = true → i.val = 0 ∧ 44+j.val ≤ 76 := by
    decide +kernel
  have hh := all ⟨t, by omega⟩ ⟨v-44, by omega⟩
  simp only [Nat.add_sub_of_le lo] at hh
  exact hh h

set_option maxRecDepth 4096 in
theorem paths (v p : Nat) (lo : 44 ≤ v) (hi : v ≤ 76)
    (hp : 1 ≤ p) (hc : v % 6 = (2*p) % 6)
    (h : passes 0 v (min p 8) = true) : p ≤ 7 ∧ v ≤ 68 := by
  have small : p < 8 := by
    by_cases hs : p < 8
    · exact hs
    have all : ∀ j : Fin 33, passes 0 (44+j.val) 8 = false := by decide +kernel
    have hh := all ⟨v-44, by omega⟩
    rw [Nat.add_sub_of_le lo] at hh
    rw [Nat.min_eq_right (by omega), hh] at h
    contradiction
  have all : ∀ i : Fin 8, ∀ j : Fin 33, 1 ≤ i.val →
      (44+j.val)%6 = (2*i.val)%6 → passes 0 (44+j.val) i.val = true →
      44+j.val ≤ 68 := by decide +kernel
  have hh := all ⟨p, small⟩ ⟨v-44, by omega⟩
  simp only [Nat.add_sub_of_le lo] at hh
  rw [Nat.min_eq_left (by omega)] at h
  exact ⟨by omega, hh hp hc h⟩

-- The only above-record scaled determinant returned by boundary.py.
theorem nonsquare (k : Nat) : k*k ≠ 440080790625000000 := by
  by_cases h : k ≤ 663385853
  · have := Nat.mul_le_mul h h
    omega
  have lower : 663385854 ≤ k := by omega
  have := Nat.mul_le_mul lower lower
  omega

end Hadamard.Boundary
