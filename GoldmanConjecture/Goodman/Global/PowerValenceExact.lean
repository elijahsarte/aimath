module

public import Goodman.Global.PowerValenceDescent
public import Goodman.Global.SparseLeading

open scoped BigOperators
open Polynomial
@[expose] public section
noncomputable section

namespace Goodman

/-- Any finite injective tuple in a single interior value fiber has size
    at most the allowed valence. -/
theorem valence_tuple_card_le {p : ℕ} {f : ℂ → ℂ} (hv : AtMostValent p f)
    {ι : Type*} [Fintype ι] (a : ι → ℂ) (hi : Function.Injective a)
    (ha : ∀ i, a i ∈ disk) (w : ℂ) (he : ∀ i, f (a i) = w) : Fintype.card ι ≤ p := by
  by_contra hn
  have hs : p+1 ≤ Fintype.card ι := by omega
  let e := Fintype.equivFin ι
  let j : Fin (p+1) → Fin (Fintype.card ι) := Fin.castLE hs
  have hj : Function.Injective j := by
    intro i k hik
    exact Fin.ext (congrArg (fun l : Fin (Fintype.card ι) => l.val) hik)
  exact hv w (a ∘ e.symm ∘ j) (fun i => ha (e.symm (j i)))
    (fun i => he (e.symm (j i))) (hi.comp (e.symm.injective.comp hj))

/-- Power fibers have at most m distinct points, including at zero. -/
theorem power_tuple_card_le {m : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (hi : Function.Injective a) (u : ℂ)
    (he : ∀ i, a i ^ m = u) : Fintype.card ι ≤ m := by
  let P : Polynomial ℂ := X^m-C u
  have hd : P.natDegree = m := by
    dsimp only [P]
    rw [natDegree_sub_C,natDegree_X_pow]
  have hP : P ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  by_contra hn
  apply hP
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hi
  · intro i
    simp [P,he i]
  · omega

/-- The converse to R21's analytic descent: a power precomposition of a
    q-valent function is at most q*m-valent. No analyticity is needed here. -/
theorem power_precomp_valence_ascent {q m : ℕ} {g : ℂ → ℂ} (hm : 0 < m)
    (hv : AtMostValent q g) : AtMostValent (q*m) (fun z => g (z^m)) := by
  classical
  intro w z hz he hi
  let u : Fin (q*m+1) → ℂ := fun i => z i ^ m
  let S : Finset ℂ := Finset.univ.image u
  have hS : S.card ≤ q := by
    have hh := valence_tuple_card_le hv (fun x : S => x.val) Subtype.val_injective (by
      intro x
      obtain ⟨i,_,hiu⟩ := Finset.mem_image.mp x.property
      change ‖x.val‖ < 1
      rw [← hiu]
      change ‖z i ^ m‖ < 1
      rw [norm_pow]
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hm)).2 (hz i)) w (by
      intro x
      obtain ⟨i,_,hiu⟩ := Finset.mem_image.mp x.property
      rw [← hiu]
      exact he i)
    simpa using hh
  have hT (v : ℂ) : (Finset.univ.filter (fun i : Fin (q*m+1) => u i = v)).card ≤ m := by
    let T : Finset (Fin (q*m+1)) := Finset.univ.filter (fun i => u i = v)
    have hh := power_tuple_card_le hm (fun x : T => z x.val)
      (hi.comp Subtype.val_injective) v (fun x => (Finset.mem_filter.mp x.property).2)
    rw [Fintype.card_coe T] at hh
    exact hh
  have hcount := Finset.card_eq_sum_card_image u (Finset.univ : Finset (Fin (q*m+1)))
  have hsum : q*m+1 = ∑ v ∈ S, (Finset.univ.filter (fun i : Fin (q*m+1) => u i = v)).card := by
    simpa [S] using hcount
  have hle : (∑ v ∈ S, (Finset.univ.filter (fun i : Fin (q*m+1) => u i = v)).card) ≤ S.card*m := by
    calc
      _ ≤ ∑ _v ∈ S, m := Finset.sum_le_sum (fun v _ => hT v)
      _ = _ := by simp
  have hmul := Nat.mul_le_mul_right m hS
  omega

/-- For analytic g, pure-power valence is exactly characterized by integer
    division of the valence budget (including fibers containing zero). -/
theorem analytic_power_precomp_valence_iff {p m : ℕ} {g : ℂ → ℂ} (hm : 0 < m)
    (hg : AnalyticOnNhd ℂ g disk) :
    AtMostValent p (fun z => g (z^m)) ↔ AtMostValent (p/m) g := by
  constructor
  · intro hv
    apply analytic_power_precomp_valence_descent hm _ hg hv
    have hmod := Nat.mod_lt p hm
    have hdiv := Nat.div_add_mod p m
    rw [Nat.mul_comm m (p/m)] at hdiv
    rw [Nat.add_mul,one_mul]
    omega
  · intro hv
    exact valence_monotone (Nat.div_mul_le_self p m) (power_precomp_valence_ascent hm hv)

end Goodman
end
end
