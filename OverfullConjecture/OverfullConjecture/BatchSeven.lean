module

public import OverfullConjecture.BatchSix

@[expose] public section

namespace OverfullConjecture

/-! R71/R72: consolidation of the R64--R70 palette arguments. Counting and
matching-realization hypotheses are explicit. No finite catalog is promoted. -/

/-- R64: different color classes are disjoint, including empty classes. -/
theorem joint_class_disjoint {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (c : α → β) (a b : β) (hab : a ≠ b) :
    Disjoint (E.filter (fun e => c e = a)) (E.filter (fun e => c e = b)) := by
  apply Finset.disjoint_left.mpr
  intro e ha hb
  exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

/-- R64: free and exposed classes consume disjoint portions of the palette. -/
theorem joint_palette_budget (k r d q z : ℕ)
    (hq : q + d = k + 1) (hz : z + r = d) (hr : 1 ≤ r) :
    q + z + (r - 1) = k := by omega

/-- R65: deletion-star balance separates used and unused exterior quotas. -/
theorem exterior_balanced_slot (m e a l : ℕ)
    (he : e ≤ 1) (hl : l ≤ 1) (h : m + e = a + l) :
    m ≤ a + 1 ∧ a ≤ m + 1 := by omega

/-- R65: a balanced partition forces the sum of large-class indicators. -/
theorem exterior_balanced_total {k : ℕ} (m e l : Fin k → ℕ) (a b : ℕ)
    (h : ∀ i, m i + e i = a + l i)
    (ht : (∑ i, m i) + (∑ i, e i) = k * a + b) :
    (∑ i, l i) = b := by
  have hs : (∑ i : Fin k, (m i + e i)) = (∑ i : Fin k, (a + l i)) :=
    Finset.sum_congr rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib] at hs
  have hc : (∑ _i : Fin k, a) = k * a := by simp
  rw [hc] at hs
  omega

/-- R65: coupled cut quotas are necessary for a cut-edge partition. -/
theorem exterior_cut_quota {k : ℕ} (t m : Fin k → ℕ) (cut : ℕ)
    (h : ∀ i, t i ≤ m i) (ht : (∑ i, t i) = cut) :
    cut ≤ ∑ i, m i := by
  rw [← ht]
  exact Finset.sum_le_sum (fun i _ => h i)

/-- R66: disjoint star assignments with disjoint palette images glue. -/
theorem linked_star_injection {α β : Type} (P : α → Prop) (f : α → β)
    (hP : ∀ x y, P x → P y → f x = f y → x = y)
    (hQ : ∀ x y, ¬ P x → ¬ P y → f x = f y → x = y)
    (hsep : ∀ x y, P x → ¬ P y → f x ≠ f y) : Function.Injective f := by
  classical
  intro x y h
  by_cases hx : P x <;> by_cases hy : P y
  · exact hP x y hx hy h
  · exact False.elim (hsep x y hx hy h)
  · exact False.elim (hsep y x hy hx h.symm)
  · exact hQ x y hx hy h

/-- R66: an exact exterior edge partition gives the deleted-graph size. -/
theorem linked_partition_size (k a b outer used : ℕ)
    (h : outer + used = k * a + b) :
    outer + used - b = k * a := by omega

/-- R67/R68: compose actual certified component recoloring paths. -/
theorem batch_seven_reach_trans {n k : ℕ} {G : Graph n}
    {c d f : ↥G.edges → Fin k} (hcd : ComponentReach G c d)
    (hdf : ComponentReach G d f) : ComponentReach G c f := by
  induction hdf with
  | base => exact hcd
  | step _ hs ih => exact ComponentReach.step ih hs

/-- R68: a continuation of a reached coloring is proper. -/
theorem batch_seven_reach_continuation {n k : ℕ} {G : Graph n}
    {c d f : ↥G.edges → Fin k} (hc : ProperAssignment G c)
    (hcd : ComponentReach G c d) (hdf : ComponentReach G d f) : ProperAssignment G f :=
  component_reach_proper hc (batch_seven_reach_trans hcd hdf)

/-- R69: independent block-component permutations preserve properness.
The component premise is that touching edges in the same block have the
same region; each region permutation preserves the block of its input. -/
theorem palette_region_permutation_proper {n k : ℕ} {ι κ : Type}
    (G : Graph n) (c : ↥G.edges → Fin k) (hc : ProperAssignment G c)
    (block : Fin k → ι) (region : ↥G.edges → κ) (σ : κ → Fin k ≃ Fin k)
    (hblock : ∀ e, block (σ (region e) (c e)) = block (c e))
    (hregion : ∀ e f, Touch e.val f.val → block (c e) = block (c f) → region e = region f) :
    ProperAssignment G (fun e => σ (region e) (c e)) := by
  intro e f hne ht heq
  have hb : block (c e) = block (c f) :=
    (hblock e).symm.trans ((congrArg block heq).trans (hblock f))
  have hr := hregion e f ht hb
  have he : σ (region e) (c e) = σ (region e) (c f) := by
    simpa only [hr] using heq
  exact hc e f hne ht ((σ (region e)).injective he)

/-- R69: a local available-color union cannot exceed its slot count or block size. -/
theorem palette_block_capacity (u h b : ℕ) (hh : u ≤ h) (hb : u ≤ b) :
    u ≤ min b h := le_min hb hh

/-- R70: the gain relative to an ordinary Hall row is nonnegative and exact. -/
theorem palette_block_gain_identity (u h b : ℕ) (hh : u ≤ h) (hb : u ≤ b) :
    u + (min b h - u) = min b h := by
  have hp := palette_block_capacity u h b hh hb
  omega

/-- R70: summing exact local gains over a disjoint partition. -/
theorem palette_partition_gain_identity {p : ℕ} (u cap : Fin p → ℕ)
    (h : ∀ i, u i ≤ cap i) :
    (∑ i : Fin p, cap i) = (∑ i : Fin p, u i) + (∑ i : Fin p, (cap i - u i)) := by
  have hs : (∑ i : Fin p, cap i) = (∑ i : Fin p, (u i + (cap i - u i))) :=
    Finset.sum_congr rfl (fun i _ => by have hi := h i; omega)
  rw [Finset.sum_add_distrib] at hs
  exact hs

/-- R70: the repair criterion is exactly the Hall inequality after accounting
for the disjoint partition of the original union palette. -/
theorem palette_deficit_repair_iff {p : ℕ} (u cap : Fin p → ℕ) (r U : ℕ)
    (hu : (∑ i, u i) = U) (h : ∀ i, u i ≤ cap i) :
    (r ≤ (∑ i : Fin p, cap i)) ↔ (r - U ≤ (∑ i : Fin p, (cap i - u i))) := by
  have hs := palette_partition_gain_identity u cap h
  rw [hu] at hs
  omega

/-- R70: nondeficient Hall rows cannot be damaged by these block moves. -/
theorem palette_nondeficient_preserved {p : ℕ} (u cap : Fin p → ℕ) (r : ℕ)
    (h : ∀ i, u i ≤ cap i) (hr : r ≤ ∑ i, u i) : r ≤ ∑ i, cap i :=
  hr.trans (Finset.sum_le_sum (fun i _ => h i))

/-- R70: for a one-hole assignment any deficient row needs exactly one unit. -/
theorem palette_one_hole_unit {α β : Type} [DecidableEq α] [DecidableEq β]
    (L : α → Finset β) (S : Finset α) (y : α) (f : α → β)
    (hf : ∀ i ∈ S, i ≠ y → f i ∈ L i)
    (hi : ∀ i ∈ S, ∀ j ∈ S, i ≠ y → j ≠ y → f i = f j → i = j)
    (hd : (listPalette L S).card < S.card) :
    S.card - (listPalette L S).card = 1 := by
  have hp := (one_hole_deficient_row L S y (one_hole_hall_lower L S y f hf hi) hd).2
  omega

/-- R70: a positive finite gain sum has a positive summand. -/
theorem palette_positive_block {p : ℕ} (g : Fin p → ℕ) :
    (1 ≤ ∑ i, g i) ↔ ∃ i, 1 ≤ g i := by
  classical
  constructor
  · intro h
    by_contra hn
    have hz : ∀ i, g i = 0 := fun i => by
      have hi : ¬ 1 ≤ g i := fun hgi => hn ⟨i, hgi⟩
      omega
    simp [hz] at h
  · rintro ⟨i, hi⟩
    exact hi.trans (Finset.single_le_sum (fun j _ => Nat.zero_le (g j)) (Finset.mem_univ i))

/-- R70: one residual demand after a chosen block is exactly truncated subtraction. -/
theorem palette_residual_step (d a b : ℕ) : d ≤ a + b ↔ d - a ≤ b := by omega

/-- R71: a projected Hall repair cannot use more gain than the whole partition. -/
theorem palette_projection_monotone {p : ℕ} (a b : Fin p → ℕ)
    (h : ∀ i, a i ≤ b i) : (∑ i, a i) ≤ ∑ i, b i :=
  Finset.sum_le_sum (fun i _ => h i)

/-- R71: a nonnegative weighted sum is a necessary condition for simultaneous repair. -/
theorem palette_weighted_demand {r : ℕ} (d g w : Fin r → ℕ)
    (h : ∀ i, d i ≤ g i) : (∑ i, w i * d i) ≤ ∑ i, w i * g i :=
  Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left (w i) (h i))

/-- R71: an upper bound on every partition's weighted gain below demand
is a sound infeasibility certificate. -/
theorem palette_weighted_obstruction {r : ℕ} (d g w : Fin r → ℕ) (B : ℕ)
    (hcap : (∑ i, w i * g i) ≤ B) (hd : B < ∑ i, w i * d i) :
    ¬ (∀ i, d i ≤ g i) := by
  intro h
  have hs := palette_weighted_demand d g w h
  omega

/-- R71: capped gains in a single row may be used without losing feasibility. -/
theorem palette_capped_pair (d a b : ℕ) :
    d ≤ a + b ↔ d ≤ min d a + min d b := by
  by_cases ha : a ≤ d
  · by_cases hb : b ≤ d
    · simp only [min_eq_right ha, min_eq_right hb]
    · have hdb : d ≤ b := by omega
      simp only [min_eq_right ha, min_eq_left hdb]
      omega
  · have hda : d ≤ a := by omega
    by_cases hb : b ≤ d
    · simp only [min_eq_left hda, min_eq_right hb]
      omega
    · have hdb : d ≤ b := by omega
      simp only [min_eq_left hda, min_eq_left hdb]
      omega

/-- R71: capping a partial gain early does not affect its capped continuation. -/
theorem palette_capped_accumulate (d a b : ℕ) :
    min d (min d a + b) = min d (a + b) := by
  by_cases ha : a ≤ d
  · rw [min_eq_right ha]
  · have hda : d ≤ a := by omega
    have hdb : d ≤ d + b := by omega
    have hab : d ≤ a + b := by omega
    simp only [min_eq_left hda, min_eq_left hdb, min_eq_left hab]

/-- R71: componentwise dominance survives every capped continuation. -/
theorem palette_capped_dominance (d a b c : ℕ) (h : a ≤ b) :
    min d (a + c) ≤ min d (b + c) :=
  min_le_min le_rfl (by omega)

end OverfullConjecture
