module
public import OverfullConjecture.StarClique

@[expose] public section
namespace OverfullConjecture.Quota.Star.CliquePlan

def peak (n r : Nat) := min (n-1) ((n*r+r)/(r+1))

def gain (p r e : Nat) := if e = 0 then 0 else min p (r*(e+1))

private theorem row {n r v e : Nat} (hv : 0 < v) :
    v ≤ gain (peak n r) r e ↔
    v+1 ≤ min n (v+e) ∧ (v-1)*(r+1) < min n (v+e)*r := by
  have eq : (v-1)*(r+1)+(r+1) = v*r+v := by
    rw [← Nat.succ_mul, show (v-1).succ = v by omega, Nat.mul_succ]
  have mm : min n (v+e)*r = min (n*r) ((v+e)*r) := by
    rcases Nat.le_total n (v+e) with h|h
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_right r h)]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_right r h)]
  rw [mm, Nat.add_mul v e, Nat.mul_comm e r]
  unfold gain peak
  split
  · omega
  rw [Nat.le_min, Nat.le_min, Nat.le_div_iff_mul_le (by omega),
    Nat.mul_succ v, Nat.mul_succ r]
  omega

/-- An integral supporting line through consecutive allowance values. -/
private theorem support (p r a : Nat) :
    ∃ t, gain p r (a+1) = gain p r a + t ∧
      ∀ e, gain p r e + t*a ≤ gain p r a + t*e := by
  by_cases ha : a = 0
  · subst a
    refine ⟨min p (r+r), by simp [gain, Nat.mul_succ], ?_⟩
    intro e
    cases e with
    | zero => simp
    | succ e =>
      simp only [gain, ite_false, Nat.succ_ne_zero, Nat.mul_zero, Nat.add_zero,
        ite_true, Nat.zero_add, Nat.mul_succ]
      rcases Nat.le_total p (r+r) with h|h
      · rw [Nat.min_eq_left h]; omega
      · rw [Nat.min_eq_right h, Nat.add_mul]; omega
  simp only [gain, ite_eq_right ha, Nat.succ_ne_zero, ite_false, Nat.mul_succ]
  by_cases hp : p ≤ r*a+r
  · refine ⟨0, by omega, fun e => ?_⟩
    simp only [Nat.zero_mul]
    split <;> omega
  let t := min r (p-(r*a+r))
  refine ⟨t, by unfold t; omega, fun e => ?_⟩
  have ht : t ≤ r := Nat.min_le_left _ _
  by_cases h : e ≤ a
  · have le := Nat.mul_le_mul_left (r-t) h
    rw [Nat.sub_mul, Nat.sub_mul] at le
    have := Nat.mul_le_mul_right a ht
    split <;> omega
  have le := Nat.mul_le_mul_left t (show a+1 ≤ e by omega)
  rw [Nat.mul_succ] at le
  by_cases he : t = r
  · rw [he]; split <;> omega
  have : p = r*a+r+t := by unfold t at *; omega
  split <;> omega

variable {k n m b s a c : Nat}

private theorem extend (plan : CliquePlan k n m b s) (e count value : Nat)
    (h : value ≤ gain (peak n (2^(k+1))) (2^(k+1)) e * count) :
    ∃ w ≤ s + value + e*count, CliquePlan k n (m+count) (b+value) w := by
  induction count generalizing value with
  | zero =>
    simp at h
    subst value
    exact ⟨s, by simp, plan⟩
  | succ count ih =>
    rw [Nat.mul_succ] at h
    let v := min value (gain (peak n (2^(k+1))) (2^(k+1)) e)
    obtain ⟨w,hw,p⟩ := ih (value-v) (by unfold v; omega)
    rw [Nat.mul_succ, show b+value = b+(value-v)+v by unfold v; omega]
    exact ⟨w+min n (v+e), by omega,
      .cons (Nat.min_le_left _ _) (fun hv => (row hv).mp (Nat.min_le_right _ _)) p⟩

private theorem upper {t g : Nat}
    (line : ∀ e, gain (peak n (2^(k+1))) (2^(k+1)) e + t*a ≤ g + t*e)
    (plan : CliquePlan k n m b s) :
    b ≤ s ∧ b + t*a*m ≤ g*m + t*(s-b) := by
  induction plan with
  | nil => simp
  | @cons m b s v w hn hv _ ih =>
    have le : v ≤ w := by
      by_cases h : 0 < v
      · have := (hv h).1; omega
      · omega
    have cap : v ≤ gain (peak n (2^(k+1))) (2^(k+1)) (w-v) := by
      by_cases h : 0 < v
      · apply (row h).mpr
        rw [show v+(w-v) = w by omega, Nat.min_eq_right hn]
        exact hv h
      · omega
    have := line (w-v)
    rw [show s+w-(b+v) = s-b+(w-v) by omega, Nat.mul_add t, Nat.mul_succ, Nat.mul_succ]
    omega

/-- Spend all spare slots as allowances, with c rows receiving one extra.
The equivalence also works for zero rows and for either endpoint c = 0,m. -/
theorem balanced_iff (hc : c ≤ m) (budget : s = b + (a*m+c)) :
    (∃ l ≤ m, ∃ w ≤ s, CliquePlan k n l b w) ↔
    let r := 2^(k+1)
    let p := peak n r
    b ≤ gain p r a * (m-c) + gain p r (a+1) * c := by
  let r := 2^(k+1)
  let p := peak n r
  let g := gain p r a
  let j := gain p r (a+1)
  change _ ↔ b ≤ g*(m-c)+j*c
  constructor
  · rintro ⟨l,hl,w,hw,plan⟩
    obtain ⟨t,eq,line⟩ := support p r a
    change j = g+t at eq
    have bound := (upper line plan).2
    have pad := Nat.mul_le_mul_right (m-l) (show t*a ≤ g by
      have h := line 0
      rw [Nat.mul_zero] at h
      change _ ≤ g+0 at h
      omega)
    rw [Nat.mul_sub, Nat.mul_sub] at pad
    have slack := Nat.mul_le_mul_left t (show w-b ≤ a*m+c by omega)
    rw [Nat.mul_add, ← Nat.mul_assoc] at slack
    rw [eq, Nat.add_mul, Nat.mul_sub]
    change b + t*a*l ≤ g*l + t*(w-b) at bound
    have := Nat.mul_le_mul_left g hc
    have := Nat.mul_le_mul_left g hl
    have := Nat.mul_le_mul_left (t*a) hl
    omega
  · intro h
    let x := min b (g*(m-c))
    obtain ⟨w,hw,plan⟩ := extend (CliquePlan.nil (k := k) (n := n)) a (m-c) x
      (Nat.min_le_right _ _)
    obtain ⟨u,hu,out⟩ := extend plan (a+1) c (b-x) (by
      change _ ≤ j*c
      unfold x
      omega)
    rw [Nat.zero_add, Nat.zero_add, Nat.sub_add_cancel hc, Nat.add_sub_of_le
      (show x ≤ b from Nat.min_le_left _ _)] at out
    rw [Nat.mul_sub] at hw
    rw [Nat.succ_mul] at hu
    have := Nat.mul_le_mul_left a hc
    exact ⟨m, Nat.le_refl _, u, by omega, out⟩

end OverfullConjecture.Quota.Star.CliquePlan

namespace OverfullConjecture.Quota.Star

/-- Direct numerical test for a family on a robust clique. Divide the
unused slots by the row count to obtain a and c. -/
theorem Ranked.clique_capacity_iff {I : Type} [DecidableEq I]
    {pool : List I} {ms : List (List I)} (k m d b a c : Nat)
    (nd : pool.Nodup) (lo : 2 ≤ pool.length) (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms)
    (hc : c ≤ m) (budget : pool.length*d = b + (a*m+c)) :
    (∃ rows : List ((I → Bool) × Nat), rows.length ≤ m ∧
      (rows.map Prod.snd).sum = b ∧
      (∀ x ∈ rows, Ranked pool ms (k+1) x.1 x.2) ∧
      ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ d) ↔
    let r := 2^(k+1)
    let p := CliquePlan.peak pool.length r
    b ≤ CliquePlan.gain p r a * (m-c) + CliquePlan.gain p r (a+1) * c :=
  (Ranked.clique_plan_iff k m d b nd lo rob pairs).trans
    (CliquePlan.balanced_iff hc budget)

end OverfullConjecture.Quota.Star
