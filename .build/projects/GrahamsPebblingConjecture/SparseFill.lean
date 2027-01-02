import ThirdDegree

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal d : ℕ}
    [DecidableRel H.Adj]

def SparseBound (H : SimpleGraph I) [DecidableRel H.Adj] (t : I) (d m : ℕ) :=
  ∀ Q : Config I, ¬ Solvable H Q t →
    (∀ i, 2 ≤ Q i → (univ.filter (H.Adj i)).card < d) → (∑ i,Q i) ≤ m

theorem sparse_fill (f : Row.Frame G r) {m : ℕ}
    (degree : SparseBound H t d m)
    (k : ℕ) (C : Config (V × I)) (big : m < score (amount C))
    (fail : ¬ Solvable (G □ H) C (r,t))
    (room : holes (amount C)+2*k ≤ d+1 ∨ k = 0) :
    ∃ D, Produces (G □ H) C D ∧ score (amount D) = score (amount C)+k := by
  induction k generalizing C with
  | zero => exact ⟨C,Produces.of_le le_rfl,rfl⟩
  | succ k ih =>
    have ex : ∃ i, 2 ≤ quota (amount C i) ∧ d ≤ (univ.filter (H.Adj i)).card := by
      by_contra! h
      exact (not_le_of_gt big) (degree _ (fun sol => fail (redeem f C sol)) h)
    obtain ⟨i,tall,deg⟩ := ex
    have count := receivers H (amount C) i d deg
    let S := univ.filter (fun j => H.Adj i j ∧ miss (amount C j) = 0)
    change _ ≤ holes (amount C) + S.card at count
    by_cases two : 1 < S.card
    · obtain ⟨j,hj,l,hl,ne⟩ := one_lt_card.mp two
      obtain ⟨a,x⟩ := (mem_filter.mp hj).2
      obtain ⟨b,y⟩ := (mem_filter.mp hl).2
      obtain ⟨D,move,up,loss⟩ := double_upgrade f C a b ne tall x y
      obtain ⟨E,go,hit⟩ := ih D (by omega) (fun win => fail (move.trans win)) (by omega)
      exact ⟨E,move.trans go,by omega⟩
    have pos : 0 < S.card := by omega
    obtain ⟨j,hj⟩ := card_pos.mp pos
    obtain ⟨edge,y⟩ := (mem_filter.mp hj).2
    have full : miss (amount C i) = 0 := by omega
    obtain ⟨D,go,up⟩ := single_upgrade f C edge tall full y
    exact ⟨D,go,by omega⟩

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.sparse_fill
