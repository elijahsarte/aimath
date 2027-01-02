import FiberRemainders

/- OpenAI Codex. A packing of short paths produces a second delivery by reserve.
Walks stop at the last neighbor, so the empty root is excluded from their supports. -/
namespace Pebbling
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem short_detour_reserve {k p : ℕ} (hg : Sufficient G p)
    (x r : V) (D : Config V) (pair : 2 ≤ D x) (vacant : D r = 0)
    (holes : (univ.filter (fun v => D v = 0)).card ≤ k)
    (y : Fin k → V) (paths : ∀ i, G.Walk x (y i))
    (simple : ∀ i, (paths i).IsPath)
    (last : ∀ i, G.Adj (y i) r)
    (before : ∀ i, r ∉ (paths i).support)
    (apart : ∀ i j v, v ∈ (paths i).support → v ∈ (paths j).support → v ≠ x → i = j)
    (budget : ∀ i, (paths i).length + 2 + p ≤ ∑ v, D v) :
    Produces G D (pile r 2) := by
  let H := univ.filter (fun v => D v = 0)
  have hr : r ∈ H := by simp [H,vacant]
  have good : ∃ i, ∀ v ∈ (paths i).support, 1 ≤ D v := by
    by_contra! bad
    choose f hf low using bad
    have inj : Function.Injective f := by
      intro i j eq
      apply apart i j (f i) (hf i) (eq.symm ▸ hf j)
      intro hx
      have := low i
      rw [hx] at this
      omega
    have sub : univ.image f ⊆ H.erase r := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      have ne : f i ≠ r := fun h => before i (h ▸ hf i)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (low i))⟩⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,card_erase_of_mem hr] at le
    have pos := card_pos.mpr ⟨r,hr⟩
    change H.card ≤ k at holes
    omega
  obtain ⟨i,hi⟩ := good
  obtain ⟨A,fit,sol,price⟩ := occupied_detour (paths i) (simple i) (last i) D pair hi
  exact packet_and_reserve hg r D A fit sol (by rw [price]; exact budget i)

#print axioms short_detour_reserve

theorem five_paths_odd_test (hg : Sufficient G (Fintype.card V))
    (x r : V) (a : Config V) (mass : (∑ v, a v) = Fintype.card V + 1)
    (pair : 2 ≤ a x) (root : a r = 0)
    (small : (univ.filter (fun v => a v = 0)).card ≤ 5)
    (large : 3 ≤ (univ.filter (fun v => a v = 0)).card)
    (y : Fin 5 → V) (paths : ∀ i, G.Walk x (y i))
    (simple : ∀ i, (paths i).IsPath) (last : ∀ i, G.Adj (y i) r)
    (before : ∀ i, r ∉ (paths i).support)
    (apart : ∀ i j v, v ∈ (paths i).support → v ∈ (paths j).support → v ≠ x → i = j)
    (short : ∀ i, (paths i).length ≤ 3) :
    Produces G (fun v => 2*a v-1) (pile r 2) := by
  let D : Config V := fun v => 2*a v-1
  let H := univ.filter fun v => a v = 0
  have same : (univ.filter fun v => D v = 0) = H := by
    ext v
    simp only [D,H,mem_filter,mem_univ,true_and]
    omega
  have count : (∑ v, D v) + Fintype.card V = 2*(Fintype.card V + 1) + H.card := by
    have eq : H.card = ∑ v, if a v = 0 then 1 else 0 := by simp [H]
    have en : Fintype.card V = ∑ _v : V, (1:ℕ) := by simp
    rw [eq,← mass,en,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    dsimp [D]
    split <;> omega
  apply short_detour_reserve hg x r D (by dsimp [D]; omega)
    (by simp [D,root]) (by rw [same]; exact small) y paths simple last before apart
  intro i
  have := short i
  change 3 ≤ H.card at large
  omega

#print axioms five_paths_odd_test
end Pebbling
