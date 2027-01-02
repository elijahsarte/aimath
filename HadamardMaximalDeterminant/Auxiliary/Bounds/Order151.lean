import Init

namespace Hadamard.Order151

def cost (a : Int) := a*(a-1)/2
def hit (a b c : Int) := if b = 0 ∧ c = 0 then 0 else cost a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sparse_charge (i j k : Fin 6) :
    let a := (i.val : Int)-2
    let b := (j.val : Int)-2
    let c := (k.val : Int)-2
    cost a + cost b + cost c ≤ 5 →
    6*a*b*c ≤ 2*(a*b+b*c+c*a + hit a b c + hit b c a + hit c a b) +
      6*(cost a*cost b + cost b*cost c + cost c*cost a) := by
  revert i j k
  decide +kernel

-- Counting the distinguished edge twice costs at most two extra units.
theorem incidence (i : Fin 6) :
    let a := (i.val : Int)-2
    let excess := (if a = 0 then 0 else 1) - a
    excess ≤ 2*cost a ∧ excess ≤ cost a+1 := by
  revert i
  decide +kernel

theorem rounding (m b : Nat) (c : Int)
    (hc : 6 ∣ c) (h : 36*(m : Int)+2*c ≤ (b : Int)) :
    36*(m : Int)+2*c ≤ ((b/12*12 : Nat) : Int) := by
  obtain ⟨k, hk⟩ := hc
  omega

private theorem tangent (d : Int) : 5*d-14 ≤ (d-1)*(d-2) := by
  have h : 0 ≤ (d-4)*(d-4) := by
    by_cases hd : d-4 ≤ 0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos hd hd
    exact Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul, Int.mul_sub] at h ⊢
  omega

theorem support_cap (d e : Int) (v t n : Nat)
    (h : (d-1)*(d-2) + (e-1)*(e-2) ≤ (v : Int)-50)
    (hn : (n : Int) ≤ d+e+2*(t : Int)) (cap : n ≤ 21) :
    n ≤ min 21 ((v-22)/5 + 2*t) := by
  have := tangent d
  have he := tangent e
  omega

-- P6(937/2000), with common denominator 720 * 2000^6.
theorem cutoff :
    24^23 * 151 * (720*2000^6) <
    (2^22*662671875)^2 * 680 *
      (720*2000^6 + 720*2000^5*937 + 360*2000^4*937^2 +
       120*2000^3*937^3 + 30*2000^2*937^4 + 6*2000*937^5 + 937^6) := by
  decide

theorem variance_cap (v : Nat) (h : 2000*(23*v-1024) < 937*23*656) :
    v ≤ 352 := by omega

def passes (t v p : Nat) : Bool :=
  let m := 16+2*t
  let r := if t ≤ 1 then 583 else 656
  let hits := min 21 ((v-22)/5 + 2*t)
  let b := (32*m + 2*v + 4*t*hits + 6*t*(t-1) - 4*p)/12*12
  decide (2000*(m*m*(23*r) + (23*v-1024)*b) < 937*b*(23*r))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem simple (t v : Nat) (ht : t ≤ 5) (lo : 50 ≤ v) (hi : v ≤ 352) (even : v % 2 = 0)
    (h : passes t v 0 = true) : t = 0 ∧ v ≤ 116 := by
  have all : ∀ i : Fin 6, ∀ j : Fin 303,
      passes i.val (50+j.val) 0 = true → i.val = 0 ∧ 50+j.val ≤ 117 := by
    decide +kernel
  have hh := all ⟨t, by omega⟩ ⟨v-50, by omega⟩
  simp only [Nat.add_sub_of_le lo] at hh
  obtain ⟨ht0, hv⟩ := hh h
  exact ⟨ht0, by omega⟩

theorem paths (v p : Nat) (lo : 50 ≤ v) (hi : v ≤ 116)
    (h : passes 0 v (min p 14) = true) : p ≤ 13 := by
  have all : ∀ j : Fin 67, passes 0 (50+j.val) 14 = false := by decide +kernel
  by_cases small : p ≤ 13
  · exact small
  have hh := all ⟨v-50, by omega⟩
  rw [Nat.add_sub_of_le lo] at hh
  rw [Nat.min_eq_right (by omega), hh] at h
  contradiction

end Hadamard.Order151
