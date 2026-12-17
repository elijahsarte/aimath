import LinearDemands

/- OpenAI Codex. Remainder obstructions for mixed-layer supplies. -/
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I} {p q : ℕ}

omit [DecidableEq V] in
private theorem split_mass (C : Config V) (a : ℕ) (h : a ≤ ∑ v, C v) :
    ∃ A B : Config V, A + B = C ∧ ∑ v, A v = a := by
  classical
  induction a with
  | zero => exact ⟨0,C,by simp⟩
  | succ a ih =>
    obtain ⟨A,B,e,ha⟩ := ih (by omega)
    obtain ⟨x,hx⟩ : ∃ x, 0 < B x := by
      by_contra! hn
      have bz : B = 0 := funext fun x => Nat.eq_zero_of_le_zero (hn x)
      rw [bz,add_zero] at e
      subst C
      omega
    refine ⟨A + pile x 1, Function.update B x (B x - 1), ?_, ?_⟩
    · rw [← e]
      funext y
      by_cases hy : y = x
      · subst y
        simp [pile]
        omega
      · simp [pile,hy]
    · simp [sum_add_distrib, pile,ha]

theorem Sufficient.packets (hg : Sufficient G p) (r : V)
    (d : ℕ) (C : Config V) (h : p*d ≤ ∑ v, C v) : Produces G C (pile r d) := by
  induction d generalizing C with
  | zero => exact Produces.of_le (fun x => by simp [pile])
  | succ d ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨A,B,e,ha⟩ := split_mass C p (by omega)
    subst C
    have hb : p*d ≤ ∑ v, B v := by
      simp only [Pi.add_apply, sum_add_distrib, ha] at h
      omega
    have eq : pile r 1 + pile r d = pile r (d+1) := by
      funext x
      by_cases hx : x = r <;> simp [pile,hx,Nat.add_comm]
    rw [← eq]
    exact (hg A ha.ge r).add (ih B hb)

def adjustedMass (C : Config (V × I)) (r : V) (p : ℕ) (i : I) :=
  (∑ x, C (x,i)) + (p-1)*C (r,i)

theorem unsolved_remainder (hg : Sufficient G p) (hh : Sufficient H q)
    (hp : 1 ≤ p) (C : Config (V × I)) (r : V) (t : I)
    (mass : p*q ≤ ∑ i, ∑ x, C (x,i)) (bad : ¬Solvable (G □ H) C (r,t)) :
    p + (p-1)*(∑ i, C (r,i)) ≤ ∑ i, adjustedMass C r p i % p := by
  let stock : Config I := fun i => adjustedMass C r p i / p
  have small : (∑ i, stock i) < q := by
    by_contra! enough
    apply bad
    apply independent_fiber_delivery C stock _ (hh stock enough t)
    intro i
    apply linear_root_credit (cost := p) (offset := 0) _ hp
    · intro d D hd
      exact hg.packets r d D (by simpa using hd)
    · rw [Nat.add_zero]
      exact Nat.mul_div_le _ _
  have bound := Nat.mul_le_mul_left p (Nat.succ_le_of_lt small)
  rw [Nat.mul_succ] at bound
  have eq : (∑ i, adjustedMass C r p i % p) + p*(∑ i, stock i) =
      (∑ i, ∑ x, C (x,i)) + (p-1)*(∑ i, C (r,i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.mod_add_div _ _
  omega

#print axioms unsolved_remainder

/-- Even the layers that leave a nonzero remainder must outnumber the
pebbles in the target column by at least two. -/
theorem unsolved_active_layers (hg : Sufficient G p) (hh : Sufficient H q)
    (hp : 1 ≤ p) (C : Config (V × I)) (r : V) (t : I)
    (mass : p*q ≤ ∑ i, ∑ x, C (x,i)) (bad : ¬Solvable (G □ H) C (r,t)) :
    (∑ i, C (r,i)) + 2 ≤ (univ.filter (fun i => adjustedMass C r p i % p ≠ 0)).card := by
  let s := univ.filter (fun i => adjustedMass C r p i % p ≠ 0)
  have h := unsolved_remainder hg hh hp C r t mass bad
  have hu : (∑ i, adjustedMass C r p i % p) ≤ (p-1)*s.card := by
    calc
      _ = ∑ i ∈ s, adjustedMass C r p i % p := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi hn
        simpa [s,hi] using hn
      _ ≤ ∑ _i ∈ s, (p-1) := by
        apply sum_le_sum
        intro i _
        have := Nat.mod_lt (adjustedMass C r p i) hp
        omega
      _ = _ := by simp [Nat.mul_comm]
  change (∑ i, C (r,i)) + 2 ≤ s.card
  by_contra! hn
  have hb := Nat.mul_le_mul_left (p-1)
    (show s.card ≤ (∑ i, C (r,i)) + 1 by omega)
  rw [Nat.mul_succ] at hb
  omega

#print axioms unsolved_active_layers

/-- Any legal partial deliveries to the target column must leave enough
waste in the remaining layers to offset the packets already delivered. -/
theorem unsolved_partial_budget (hg : Sufficient G p) (hh : Sufficient H q)
    (C : Config (V × I)) (r : V) (t : I) (B : I → Config V) (k : Config I)
    (plan : Produces (G □ H) C (fun z => B z.2 z.1 + pile r (k z.2) z.1))
    (bad : ¬Solvable (G □ H) C (r,t)) :
    p + p * (∑ i, k i) + (∑ i, ∑ x, B i x) ≤
      p*q + ∑ i, (∑ x, B i x) % p := by
  let m := fun i => ∑ x, B i x
  let stock : Config I := fun i => m i / p + k i
  have small : (∑ i, stock i) < q := by
    by_contra! enough
    apply bad
    apply plan.trans
    apply independent_fiber_delivery _ stock _ (hh stock enough t)
    intro i
    have hb := hg.packets r (m i / p) (B i) (Nat.mul_div_le _ _)
    have eq : pile r (stock i) = pile r (m i / p) + pile r (k i) := by
      funext x
      by_cases hx : x = r <;> simp [pile,stock,hx]
    rw [eq]
    exact hb.add (Produces.of_le le_rfl)
  have bound := Nat.mul_le_mul_left p (Nat.succ_le_of_lt small)
  simp only [stock, sum_add_distrib, Nat.mul_succ, Nat.mul_add] at bound
  have eq : (∑ i, m i % p) + p * (∑ i, m i / p) = ∑ i, m i := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.mod_add_div _ _
  change p + p * (∑ i, k i) + (∑ i, m i) ≤ p*q + ∑ i, m i % p
  omega

#print axioms unsolved_partial_budget
end Pebbling
