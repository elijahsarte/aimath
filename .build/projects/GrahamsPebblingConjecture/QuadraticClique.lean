import DonorBonus
import Dense

namespace Pebbling
open Finset SimpleGraph
universe u v
variable {V : Type v} {I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {r : V} {p : ℕ} {C : Config (V × I)} {t : I}

theorem expensive_empty (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (D : Config V) (large : p < ∑ x, D x) (bad : ¬ Produces G D (pile r 2)) : D r = 0 := by
  by_contra! pos
  have stock : pile r 1 ≤ D := by
    intro x
    by_cases e : x = r <;> simp [pile,e]
    omega
  have split : pile r 1 + (D - pile r 1) = D := by
    ext x
    have h : pile r 1 x ≤ D x := stock x
    simp only [Pi.add_apply,Pi.sub_apply]
    omega
  have eq := congrArg (fun A : Config V => ∑ x, A x) split
  simp only [Pi.add_apply,sum_add_distrib] at eq
  have count : (∑ x, pile r 1 x) = 1 := by simp [pile]
  have route := (Produces.of_le (G := G) (le_refl (pile r 1))).add
    (base (D - pile r 1) (by omega))
  rw [split,unit_pair] at route
  exact bad route

theorem universal_donor_pairs {d : ℕ}
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (expensive : ∀ i, i ≠ t → Fintype.card V + d < layerCost C i)
    (bad : ¬ Solvable (withClique G I) C (r,t)) (j : I) (hj : j ≠ t) :
    Fintype.card I + d ≤ layerPairs C j := by
  obtain ⟨D,pairs,cost,fail⟩ := donor_bonus base expensive bad j hj
  have e := expensive j hj
  have cap : (∑ x, (D x + 1) / 2) ≤ ∑ x, D x :=
    sum_le_sum fun x _ => by omega
  have empty := expensive_empty base D (by omega) fail
  have h (x : V) : (D x + 1) / 2 + (if x = r then 1 else 0) ≤ D x / 2 + 1 := by
    split <;> grind
  have total := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,smul_eq_mul,mul_one,
    card_univ] at total
  omega

omit [DecidableEq V] in
theorem donor_mass_bound {a : ℕ}
    (size : (∑ z, C z) ≤ Fintype.card I * p)
    (expensive : ∀ i, i ≠ t → p < layerCost C i)
    (pairs : ∀ i, i ≠ t → a ≤ layerPairs C i) :
    (Fintype.card I - 1) * (a + 1) ≤ p := by
  have layerMass (i : I) (hi : i ∈ univ.erase t) :
      p + (a + 1) ≤ ∑ x, C (x,i) := by
    have ne := (mem_erase.mp hi).1
    have eq : layerCost C i + layerPairs C i = ∑ x, C (x,i) := by
      unfold layerCost layerPairs
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by omega
    have := expensive i ne
    have := pairs i ne
    omega
  have h := sum_le_sum layerMass
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ t),card_univ,Nat.mul_add] at h
  rw [Fintype.sum_prod_type,sum_comm] at size
  have split := sum_erase_add univ (fun i => ∑ x, C (x,i)) (mem_univ t)
  have card := card_erase_add_one (mem_univ t)
  rw [card_erase_of_mem (mem_univ t),card_univ] at card
  have eq := congrArg (· * p) card
  rw [Nat.add_mul,Nat.one_mul] at eq
  omega

theorem quadratic_clique_reduction {d : ℕ}
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (small : ∀ (J : Type u) [Fintype J] [DecidableEq J],
      (Fintype.card J - 1) * (Fintype.card J + d + 1) ≤ Fintype.card V + d →
      ∀ (s : J) (D : Config (V × J)), (∑ z, D z) = Fintype.card J * (Fintype.card V + d) →
        Solvable (withClique G J) D (r,s))
    (C : Config (V × I)) (t : I) (size : Fintype.card I * (Fintype.card V + d) ≤ ∑ z, C z) :
    Solvable (withClique G I) C (r,t) := by
  let p := Fintype.card V + d
  classical
  by_contra bad
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (s : J) (D : Config (V × J)), Fintype.card J = n ∧
      (∑ z, D z) = Fintype.card J * p ∧ ¬ Solvable (withClique G J) D (r, s)
  obtain ⟨C', le, mass⟩ := subconfig_of_size C _ size
  have existsFailure : ∃ n, fails n :=
    ⟨Fintype.card I, I, inferInstance, inferInstance, t, C', rfl, mass,
      fun h => bad ((Produces.of_le le).trans h)⟩
  obtain ⟨J, fintype, decEq, s, D, order, mass, failsD⟩ := Nat.find_spec existsFailure
  have expensive (j : J) (ne : j ≠ s) : p < layerCost D j := by
    by_contra! cheap
    let keep : Finset J := univ.erase j
    have hs : s ∈ keep := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    have cheapOutside (i : J) (hi : i ∈ keepᶜ) : layerCost D i ≤ p := by
      have eq : i = j := by simpa [keep] using hi
      rwa [eq]
    obtain ⟨sizeKeep, lift⟩ := retain_bound G keep ⟨s, hs⟩ r p D mass.ge cheapOutside
    obtain ⟨E, leE, massE⟩ := subconfig_of_size _ _ sizeKeep
    have cardKeep : Fintype.card keep = keep.card := Fintype.card_coe _
    have smaller : keep.card < Nat.find existsFailure := by
      have ha : keep.card + 1 = Fintype.card J := by
        simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
      omega
    have contra : fails keep.card := by
      refine ⟨keep, inferInstance, inferInstance, ⟨s, hs⟩, E, cardKeep, ?_, ?_⟩
      · simpa only [cardKeep] using massE
      · exact fun h => failsD (lift ((Produces.of_le leE).trans h))
    exact (not_le_of_gt smaller) (Nat.find_min' existsFailure contra)
  have h := donor_mass_bound mass.le expensive (universal_donor_pairs base expensive failsD)
  exact failsD (small J h s D mass)

end Pebbling
#print axioms Pebbling.quadratic_clique_reduction
