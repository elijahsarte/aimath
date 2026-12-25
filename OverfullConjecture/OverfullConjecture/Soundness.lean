module

public import OverfullConjecture.Capacity

public section

namespace OverfullConjecture

/-- Every proper coloring obeys the odd-set packing constraint. -/
theorem coloring_no_overfull {n k : ℕ} (G : Graph n)
    (hc : Colorable G k) : ¬ HasOverfull G k := by
  classical
  obtain ⟨c, proper⟩ := hc
  rintro ⟨S, hS⟩
  let A := ↥(inside G S)
  let B := ↥S
  let lift : A → ↥G.edges := fun e => ⟨e.val, (Finset.mem_filter.mp e.property).1⟩
  let cc : A → Fin k := fun e => c (lift e)
  have fiberBound (i : Fin k) : Fintype.card {e : A // cc e = i} ≤ S.card / 2 := by
    let T := {e : A // cc e = i}
    let endpoint : T × Bool → B := fun x =>
      if x.2 then
        ⟨x.1.val.val.2, (Finset.mem_filter.mp x.1.val.property).2.2⟩
      else
        ⟨x.1.val.val.1, (Finset.mem_filter.mp x.1.val.property).2.1⟩
    have hinj : Function.Injective endpoint := by
      rintro ⟨x, b⟩ ⟨y, b'⟩ heq
      have hv := congrArg Subtype.val heq
      have ht : Touch x.val.val y.val.val := by
        cases b <;> cases b' <;> simp [endpoint] at hv <;>
          unfold Touch <;> tauto
      have hxy : x = y := by
        apply Subtype.ext
        apply Subtype.ext
        by_contra hne
        have hne' : lift x.val ≠ lift y.val := by
          intro h
          exact hne (congrArg (fun e : ↥G.edges => e.val) h)
        exact (proper (lift x.val) (lift y.val) hne' ht)
          (x.property.trans y.property.symm)
      subst y
      have hb : b = b' := by
        have ho := G.ordered x.val.val (Finset.mem_filter.mp x.val.property).1
        cases b <;> cases b' <;> simp [endpoint] at hv ⊢
        all_goals first | exact (ne_of_lt ho) hv | exact (ne_of_lt ho) hv.symm
      exact Prod.ext rfl hb
    have hcard := Fintype.card_le_of_injective endpoint hinj
    change Fintype.card (T × Bool) ≤ Fintype.card (↥S) at hcard
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hcard
    change Fintype.card T ≤ S.card / 2
    omega
  let pack : A → Σ i : Fin k, {e : A // cc e = i} := fun e => ⟨cc e, ⟨e, rfl⟩⟩
  have hpack : Function.Injective pack := by
    intro a b h
    exact congrArg (fun p : Σ i : Fin k, {e : A // cc e = i} => p.2.val) h
  have hcard := Fintype.card_le_of_injective pack hpack
  change Fintype.card A ≤ Fintype.card (Σ i : Fin k, {e : A // cc e = i}) at hcard
  rw [Fintype.card_sigma] at hcard
  have hsum := sum_capacity (fun i : Fin k => Fintype.card {e : A // cc e = i}) fiberBound
  have hbound : (inside G S).card ≤ k * (S.card / 2) := by
    exact le_trans (by simpa only [A, Fintype.card_coe] using hcard) hsum
  exact (Nat.not_lt.mpr hbound) hS

end OverfullConjecture
