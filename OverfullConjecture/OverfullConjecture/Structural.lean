module

public import OverfullConjecture.Reduction

@[expose] public section

namespace OverfullConjecture

/-- Every noncolorable graph contains an edge-minimal noncolorable subgraph. -/
theorem critical_core_exists : CriticalCoreExistence := by
  classical
  intro n k G hG
  let P : ℕ → Prop := fun m => ∃ H : Graph n,
    H.edges ⊆ G.edges ∧ ¬ Colorable H k ∧ H.edges.card = m
  have hex : ∃ m, P m := ⟨G.edges.card, G, fun _ he => he, hG, rfl⟩
  obtain ⟨H, hHG, hH, hcard⟩ := Nat.find_spec hex
  refine ⟨H, hHG, hH, ?_⟩
  intro J hJ
  by_contra hbad
  have hjsub := (Finset.ssubset_def.mp hJ).1
  have hj : P J.edges.card := ⟨J, fun _ he => hHG (hjsub he), hbad, rfl⟩
  have hmin := Nat.find_min' hex hj
  have hlt := Finset.card_lt_card hJ
  omega

/-- Deletion does not increase maximum degree. -/
theorem delta_mono {n : ℕ} {G H : Graph n} (h : H.edges ⊆ G.edges) :
    delta H ≤ delta G := by
  unfold delta
  apply Finset.sup_le
  intro v hv
  apply le_trans _ (Finset.le_sup (f := degree G) hv)
  unfold degree
  apply Finset.card_le_card
  intro e he
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h hm, hp⟩

/-- A fixed-palette version of the missing Vizing upper bound. -/
def VizingUpper : Prop := ∀ (n : ℕ) (G : Graph n), Colorable G (delta G + 1)

/-- Enlarging a palette preserves proper edge coloring. -/
theorem colorable_palette_mono {n k l : ℕ} {G : Graph n} (h : k ≤ l)
    (hc : Colorable G k) : Colorable G l := by
  obtain ⟨c, hp⟩ := hc
  refine ⟨fun e => ⟨(c e).val, lt_of_lt_of_le (c e).isLt h⟩, ?_⟩
  intro e f hef ht hcf
  apply hp e f hef ht
  exact Fin.ext (congrArg (fun x : Fin l => x.val) hcf)

/-- Conditional on Vizing, a fixed-palette critical core retains maximum degree. -/
theorem critical_core_delta (hv : VizingUpper) {n k : ℕ} {H : Graph n}
    (hd : delta H ≤ k) (hc : CriticalAt H k) : delta H = k := by
  by_contra hne
  have hlt : delta H + 1 ≤ k := by omega
  exact hc.1 (colorable_palette_mono hlt (hv n H))

/-- It suffices to settle deletion-critical graphs with their own maximum degree.
The only additional premise is the explicitly stated Vizing upper bound. -/
theorem critical_suffices (hv : VizingUpper)
    (hcrit : ∀ (n : ℕ) (H : Graph n), n < 3 * delta H →
      CriticalAt H (delta H) → HasOverfull H (delta H)) : Conjecture := by
  apply finish_converse
  intro n G hd hno
  by_contra hn
  obtain ⟨H, hsub, hc⟩ := critical_core_exists n (delta G) G hn
  have heq := critical_core_delta hv (delta_mono hsub) hc
  have hdH : n < 3 * delta H := by rw [heq]; exact hd
  have hcH : CriticalAt H (delta H) := by rw [heq]; exact hc
  have ho := hcrit n H hdH hcH
  rw [heq] at ho
  exact hno (overfull_mono hsub ho)

/-- In a deletion-critical graph an overfull induced set must contain every edge. -/
theorem critical_witness_spans_edges {n k : ℕ} {G : Graph n}
    (hc : CriticalAt G k) {S : Finset (Fin n)} (ho : OverfullAt G k S) :
    inside G S = G.edges := by
  classical
  let H : Graph n := ⟨inside G S, fun e he => G.ordered e (Finset.mem_filter.mp he).1⟩
  have hs : H.edges ⊆ G.edges := fun _ he => (Finset.mem_filter.mp he).1
  by_contra hne
  have hstrict : H.edges ⊂ G.edges := by
    apply Finset.ssubset_def.mpr
    refine ⟨hs, ?_⟩
    intro hr
    exact hne (Finset.Subset.antisymm hs hr)
  have hi : inside H S = inside G S := by
    ext e
    simp only [inside, H, Finset.mem_filter]
    tauto
  have hoH : HasOverfull H k := by
    refine ⟨S, ?_⟩
    unfold OverfullAt at ho ⊢
    rw [hi]
    exact ho
  exact coloring_no_overfull H (hc.2 H hstrict) hoH

end OverfullConjecture
