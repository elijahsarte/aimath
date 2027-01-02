import OddDegree

namespace Pebbling.BlockedRows
open Finset SimpleGraph
variable {I X : Type*} [DecidableEq I] [Fintype I] [DecidableEq X]
    {H : SimpleGraph I} {G : SimpleGraph X} {p : ℕ}

theorem saturate (q : Config X → ℕ) (C : Config X)
    (limit : ∀ D, Produces G C D → q D < p) :
    ∃ D, Produces G C D ∧ q C ≤ q D ∧ ∀ E, Produces G D E → q E ≤ q D := by
  have step (n : ℕ) (A : Config X) (hit : Produces G C A) (inc : q C ≤ q A) (room : p ≤ q A+n) :
      ∃ D, Produces G C D ∧ q C ≤ q D ∧ ∀ E, Produces G D E → q E ≤ q D := by
    induction n generalizing A with
    | zero => have := limit A hit; omega
    | succ n ih =>
      by_cases done : ∀ E, Produces G A E → q E ≤ q A
      · exact ⟨A,hit,inc,done⟩
      push Not at done
      obtain ⟨E,go,up⟩ := done
      exact ih E (hit.trans go) (by omega) (by omega)
  exact step p C (Produces.of_le le_rfl) le_rfl (by omega)

def blocked (H : SimpleGraph I) (B : Finset I) (i : I) :=
  ∀ j, H.Adj i j → j ∉ B → i ∈ B ∧ ∀ k, H.Adj i k → k ∉ B → j = k

noncomputable def budget (H : SimpleGraph I) (B : Finset I) (cap : I → ℕ) (a : ℕ) (i : I) :=
  open Classical in if blocked H B i then cap i else min a (cap i)

def mask (m : I → ℕ) := univ.filter (fun i => m i ≠ 0)

omit [DecidableEq I] in
theorem mask_size (m : I → ℕ) : (mask m).card ≤ ∑ i, m i := by
  have h := sum_le_sum (s := univ) (f := fun i => if m i ≠ 0 then 1 else 0)
    (g := m) (fun i _ => by split <;> omega)
  rw [← sum_filter] at h
  simpa [mask] using h

omit [DecidableEq I] [Fintype I] in
theorem upper (B : Finset I) (cap q : I → ℕ) (a : ℕ) (i : I)
    (le : q i ≤ cap i) (stuck : a < q i → blocked H B i) :
    q i ≤ budget H B cap a i := by
  unfold budget
  split
  · exact le
  rename_i free
  exact le_min (le_of_not_gt (fun h => free (stuck h))) le

omit [DecidableEq I] in
theorem certificate (q m : Config X → Config I) (cap : I → ℕ) (a c T : ℕ)
    (C : Config X) (goal : Config X)
    (start : T + (∑ i, m C i) ≤ c*(∑ i, q C i) + 4*Fintype.card I)
    (limit : ∀ D, ¬ Produces G D goal → (∑ i, q D i) < p ∧ ∀ i, q D i ≤ cap i)
    (upgrade : ∀ D i, a < q D i → ¬ blocked H (mask (m D)) i →
      ∃ E, Produces G D E ∧ (∑ j, q E j) = (∑ j, q D j)+1 ∧
        (∑ j, m E j) ≤ (∑ j, m D j)+c)
    (test : ∀ B : Finset I, c*min (p-1) (∑ i, budget H B cap a i) + 4*Fintype.card I <
      T+B.card) : Produces G C goal := by
  by_contra fail
  let good (D : Config X) := T + (∑ i, m D i) ≤ c*(∑ i, q D i) + 4*Fintype.card I
  let value (D : Config X) := if good D then (∑ i, q D i)+1 else 0
  have bound (D) (hit : Produces G C D) := limit D (fun h => fail (hit.trans h))
  obtain ⟨D,go,inc,top⟩ := saturate (G := G) (p := p+1) value C (by
    intro D hit
    have := (bound D hit).1
    unfold value
    split <;> omega)
  have ok : good D := by
    by_contra bad
    have init : good C := start
    simp [value,init,bad] at inc
  have le (i : I) : q D i ≤ budget H (mask (m D)) cap a i := by
    apply upper _ _ _ _ _ ((bound D go).2 i)
    intro tall
    by_contra free
    obtain ⟨E,move,gain,cost⟩ := upgrade D i tall free
    have ok' : good E := by
      unfold good at *
      rw [gain,Nat.mul_add,Nat.mul_one]
      omega
    have := top E move
    simp [value,ok,ok',gain] at this
  have use := sum_le_sum (s := univ) fun i _ => le i
  have result := test (mask (m D))
  have card := mask_size (m D)
  have h := (bound D go).1
  have pay := Nat.mul_le_mul_left c (show (∑ i, q D i) ≤
    min (p-1) (∑ i, budget H (mask (m D)) cap a i) by omega)
  unfold good at ok
  omega

omit [DecidableEq I] in
theorem escape {m : I → ℕ} {i : I} (free : ¬ blocked H (mask m) i) :
    ∃ j, H.Adj i j ∧ m j = 0 ∧ (m i = 0 ∨ ∃ k, H.Adj i k ∧ m k = 0 ∧ j ≠ k) := by
  by_contra bad
  apply free
  intro j edge out
  have hj : m j = 0 := by simpa [mask] using out
  constructor
  · simp only [mask,mem_filter,mem_univ,true_and]
    exact fun e => bad ⟨j,edge,hj,Or.inl e⟩
  intro k next away
  have hk : m k = 0 := by simpa [mask] using away
  exact Classical.byContradiction fun ne => bad ⟨j,edge,hj,Or.inr ⟨k,next,hk,ne⟩⟩

end Pebbling.BlockedRows
#print axioms Pebbling.BlockedRows.certificate
