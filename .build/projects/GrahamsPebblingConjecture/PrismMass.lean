import PrismSeed

namespace Pebbling
open Finset SimpleGraph
universe u v
variable {V : Type v} {I : Type u} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {C : Config (V × I)} {t : I} {r : V} {d : ℕ}

theorem donor_mass_deficit
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (expensive : ∀ i, i ≠ t → Fintype.card V + d < layerCost C i)
    (bad : ¬ Solvable (withClique G I) C (r,t)) (j : I) (hj : j ≠ t) :
    (∑ x, C (x,j)) + (Fintype.card I - 1) ≤ 2 * layerPairs C j + Fintype.card V := by
  obtain ⟨D,pairs,cost,fail⟩ := donor_bonus base expensive bad j hj
  have e := expensive j hj
  have cap : (∑ x, (D x + 1) / 2) ≤ ∑ x, D x := sum_le_sum fun x _ => by omega
  have empty := expensive_empty base D (by omega) fail
  have h (x : V) : (D x + 1) / 2 + (if x = r then 1 else 0) ≤ D x / 2 + 1 := by
    split <;> grind
  have total := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,smul_eq_mul,mul_one,
    card_univ] at total
  have eq : layerCost C j + layerPairs C j = ∑ x, C (x,j) := by
    unfold layerCost layerPairs
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by omega
  omega

theorem prism_mass
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (expensive : ∀ i, i ≠ t → Fintype.card V + d < layerCost C i)
    (bad : ¬ Solvable (withClique G I) C (r,t))
    (large : Fintype.card I * (Fintype.card V + d) ≤ ∑ z, C z)
    (many : 3 ≤ Fintype.card I) :
    ∃ j, j ≠ t ∧ ∃ T : Config V, ¬ Solvable (withClique G Bool)
        (prismStock T (fiberAt C j)) (r,false) ∧
      Fintype.card V + Fintype.card I * d +
        (Fintype.card I - 1) * (Fintype.card I - 1) ≤ 4 * ∑ x, T x := by
  classical
  let S := univ.erase t
  have card : S.card = Fintype.card I - 1 := by simp [S]
  obtain ⟨j,hj,minimum⟩ := exists_min_image S (layerPairs C) (card_pos.mp (by omega))
  have jt := (mem_erase.mp hj).1
  let R : Config (V × I) := fun z => if z.2 = j then 0 else C z
  let T := compressed R t
  refine ⟨j,jt,T,?_,?_⟩
  · intro solved
    have split : R + layer j (fiberAt C j) = C := by
      ext ⟨x,i⟩
      by_cases eq : i = j <;> simp [R,layer,fiberAt,eq]
    have send := (compress_legal G R t).add
      (Produces.of_le (le_refl (layer j (fiberAt C j))))
    rw [split] at send
    exact bad (send.trans (prism_lift jt solved))
  have result : (∑ x, T x) = (∑ x, C (x,t)) + ∑ i ∈ S.erase j, layerPairs C i := by
    unfold T compressed
    rw [sum_comm,← sum_erase_add univ (fun i => ∑ x, sent R t (x,i)) (mem_univ t)]
    change (∑ i ∈ S, ∑ x, sent R t (x,i)) + _ = _
    rw [← sum_erase_add S (fun i => ∑ x, sent R t (x,i)) hj]
    have eq : (∑ i ∈ S.erase j, ∑ x, sent R t (x,i)) =
        ∑ i ∈ S.erase j, layerPairs C i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ne,rest⟩ := mem_erase.mp hi
      simp [sent,R,ne,(mem_erase.mp rest).1,layerPairs]
    rw [eq]
    simp [R,sent,Ne.symm jt,add_comm]
  have h := sum_le_sum (s := S) (fun i hi =>
    donor_mass_deficit base expensive bad i (mem_erase.mp hi).1)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    ← mul_sum,card] at h
  have lo := sum_le_sum (s := S.erase j) (fun i hi => minimum i (mem_erase.mp hi).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hj] at lo
  have lim : layerPairs C j ≤ (S.card - 1) * layerPairs C j :=
    Nat.le_mul_of_pos_left _ (by omega)
  have split := sum_erase_add S (layerPairs C) hj
  have mass : (∑ i ∈ S, ∑ x, C (x,i)) + (∑ x, C (x,t)) = ∑ z, C z := by
    rw [Fintype.sum_prod_type,sum_comm (f := fun x i => C (x,i))]
    exact sum_erase_add univ (fun i => ∑ x, C (x,i)) (mem_univ t)
  have eq := congrArg (· * Fintype.card V) (show Fintype.card I - 1 + 1 = Fintype.card I by omega)
  rw [Nat.add_mul,Nat.one_mul] at eq
  rw [Nat.mul_add] at large
  omega

theorem quarter_prism_clique {d : ℕ}
    (base : ∀ D : Config V, Fintype.card V + d ≤ ∑ x, D x → Solvable G D r)
    (seed : ∀ T D : Config V, Fintype.card V + d < ∑ x, (D x + 1) / 2 →
      (2 * (Fintype.card V + d) ≤ (∑ x, T x) + ∑ x, D x ∨ Fintype.card V + 3*d + 4 ≤ 4 * ∑ x, T x) →
      Solvable (withClique G Bool) (prismStock T D) (r,false))
    (C : Config (V × I)) (t : I) (size : Fintype.card I * (Fintype.card V + d) ≤ ∑ z, C z) :
    Solvable (withClique G I) C (r,t) := by
  let p := Fintype.card V + d
  classical
  by_contra bad
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (s : J) (D : Config (V × J)), Fintype.card J = n ∧
      Fintype.card J * p ≤ (∑ z, D z) ∧ ¬ Solvable (withClique G J) D (r,s)
  have existsFailure : ∃ n, fails n :=
    ⟨_, I, inferInstance, inferInstance, t, C, rfl, size, bad⟩
  obtain ⟨J, fintype, decEq, s, D, order, mass, failsD⟩ := Nat.find_spec existsFailure
  have expensive (j : J) (ne : j ≠ s) : p < layerCost D j := by
    by_contra! cheap
    let keep : Finset J := univ.erase j
    have hs : s ∈ keep := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    have cheapOutside (i : J) (hi : i ∈ keepᶜ) : layerCost D i ≤ p := by
      have eq : i = j := by simpa [keep] using hi
      rwa [eq]
    obtain ⟨sizeKeep, lift⟩ := retain_bound G keep ⟨s, hs⟩ r p D mass cheapOutside
    have cardKeep : Fintype.card keep = keep.card := Fintype.card_coe _
    have smaller : keep.card < Nat.find existsFailure := by
      have ha : keep.card + 1 = Fintype.card J := by
        simpa only [keep, card_univ] using card_erase_add_one (mem_univ j)
      omega
    have contra : fails keep.card := by
      refine ⟨keep, inferInstance, inferInstance, ⟨s, hs⟩, retained keep ⟨s, hs⟩ D, cardKeep, ?_, ?_⟩
      · simpa only [cardKeep] using sizeKeep
      · exact fun h => failsD (lift h)
    exact (not_le_of_gt smaller) (Nat.find_min' existsFailure contra)
  let S := univ.erase s
  have card : S.card + 1 = Fintype.card J := by
    simpa only [S,card_univ] using card_erase_add_one (mem_univ s)
  have total : Fintype.card J * p ≤ (∑ i ∈ S, ∑ x, D (x,i)) + ∑ x, D (x,s) := by
    rw [sum_erase_add univ (fun i => ∑ x, D (x,i)) (mem_univ s)]
    rwa [Fintype.sum_prod_type,sum_comm] at mass
  by_cases non : S.Nonempty
  · obtain ⟨i,hi⟩ := non
    have is := (mem_erase.mp hi).1
    by_cases extra : (S.erase i).Nonempty
    · obtain ⟨j,hj⟩ := extra
      have many : 3 ≤ Fintype.card J := by
        have h := card_pos.mpr (show (S.erase i).Nonempty from ⟨j,hj⟩)
        rw [card_erase_of_mem hi] at h
        omega
      obtain ⟨l,ls,T,no,lower⟩ := prism_mass base expensive failsD mass many
      have hd := Nat.mul_le_mul_right d many
      have hm := Nat.mul_self_le_mul_self (show 2 ≤ Fintype.card J - 1 by omega)
      exact no (seed T (fiberAt D l) (expensive l ls) (Or.inr (by omega)))
    · have eq : S = {i} := by
        have := not_nonempty_iff_eq_empty.mp extra
        rw [← insert_erase hi,this]; simp
      rw [eq,card_singleton] at card
      rw [eq,sum_singleton,← card] at total
      have good := seed (fiberAt D s) (fiberAt D i) (expensive i is)
        (Or.inl (by unfold fiberAt; unfold p at total; omega))
      exact failsD ((Produces.of_le (distinct_supply D is.symm)).trans (prism_lift is good))
  · have eq := not_nonempty_iff_eq_empty.mp non
    rw [eq,card_empty] at card
    rw [eq,sum_empty,zero_add,← card,zero_add,one_mul] at total
    have route := (base (fiberAt D s) total).layer (⊤ : SimpleGraph J) s
    rw [layer_pile] at route
    apply failsD
    apply Produces.trans _ route
    apply Produces.of_le
    intro ⟨x,l⟩
    by_cases h : l = s <;> simp [layer,fiberAt,h]

end Pebbling
#print axioms Pebbling.quarter_prism_clique
