import FiberRemainders

namespace Pebbling
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem folded_detour_reserve {k p : ℕ} (hg : Sufficient G p)
    (x r g e : V) (D : Config V) (pair : 2 ≤ D x) (vacant : D r = 0)
    (holes : (univ.filter (fun v => D v = 0)).card ≤ k+1)
    (empty : D g = 0) (exit : D e = 0) (distinct : g ≠ r) (different : e ≠ g)
    (y : Fin k → V) (paths : ∀ i, G.Walk x (y i))
    (simple : ∀ i, (paths i).IsPath)
    (last : ∀ i, G.Adj (y i) r)
    (before : ∀ i, r ∉ (paths i).support)
    (apart : ∀ i j v, v ∈ (paths i).support → v ∈ (paths j).support → v ≠ x → i = j)
    (fold : ∀ i, g ∈ (paths i).support → e ∈ (paths i).support)
    (budget : ∀ i, (paths i).length + 2 + p ≤ ∑ v, D v) :
    Produces G D (pile r 2) := by
  let H := univ.filter (fun v => D v = 0)
  have hr : r ∈ H := by simp [H,vacant]
  have good : ∃ i, ∀ v ∈ (paths i).support, 1 ≤ D v := by
    by_contra! bad
    have alt : ∀ i, ∃ v ∈ (paths i).support, v ≠ g ∧ D v < 1 := by
      intro i
      obtain ⟨v,hv,lo⟩ := bad i
      by_cases h : v = g
      · exact ⟨e,fold i (h ▸ hv),different,by omega⟩
      exact ⟨v,hv,h,lo⟩
    choose f hf diff low using alt
    have inj : Function.Injective f := by
      intro i j eq
      apply apart i j (f i) (hf i) (eq.symm ▸ hf j)
      intro hx
      have := low i
      rw [hx] at this
      omega
    have sub : univ.image f ⊆ (H.erase r).erase g := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      have ne : f i ≠ r := fun h => before i (h ▸ hf i)
      exact mem_erase.mpr ⟨diff i,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (low i))⟩⟩⟩
    have hgmem : g ∈ H.erase r := mem_erase.mpr ⟨distinct,by simp [H,empty]⟩
    have posg := card_pos.mpr ⟨g,hgmem⟩
    rw [card_erase_of_mem hr] at posg
    have le := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,card_erase_of_mem hgmem,card_erase_of_mem hr] at le
    have pos := card_pos.mpr ⟨r,hr⟩
    change H.card ≤ k+1 at holes
    omega
  obtain ⟨i,hi⟩ := good
  obtain ⟨A,fit,sol,price⟩ := occupied_detour (paths i) (simple i) (last i) D pair hi
  exact packet_and_reserve hg r D A fit sol (by rw [price]; exact budget i)

#print axioms folded_detour_reserve
end Pebbling
