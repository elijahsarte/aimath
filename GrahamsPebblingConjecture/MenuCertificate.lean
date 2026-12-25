import MenuPriority

namespace Pebbling.Layer.Stable

/-- Each prefix contributes its reward gap times a witnessed shortage.
The witness need not maximize the shortage. -/
inductive LossBound (e t : Int) (xs : List Point) :
    Nat → List (Int × Nat) → Nat → Prop where
  | nil {b} : LossBound e t xs b [] 0
  | step {b w s rs a k} : b ≤ w → LossBound e t xs w rs a →
      (k = 0 ∨ ∃ i, i ≤ e+t ∧
        depth e t i xs + k ≤ demand i (s :: rs.map Prod.fst)) →
      LossBound e t xs b ((s,w) :: rs) (a + (w-b)*k)

variable {e t : Int} {xs : List Point} {b c m a : Nat}
    {rs : List (Int × Nat)} {ys : List Int}

private theorem shortage_le {g k} (p : Plan e t xs g b rs ys m c)
    (h : k = 0 ∨ ∃ i, i ≤ e+t ∧
      depth e t i xs + k ≤ demand i (rs.map Prod.fst)) : k ≤ m := by
  rcases h with rfl | ⟨i,hi,h⟩
  · exact Nat.zero_le _
  obtain ⟨fit,l,len,perm⟩ := p.feasible
  obtain ⟨jobs,u,q,r,ok⟩ := pack_suffixes e t xs ys fit
  have skip : CanSkip e t xs (rs.map Prod.fst) m :=
    ⟨jobs,u,l,by omega,(q.append_right _).trans perm,r,ok⟩
  have := skip.bound i hi
  omega

theorem LossBound.sound (h : LossBound e t xs b rs a)
    {g} (p : Plan e t xs g b rs ys m c) : a + b*m ≤ c := by
  induction h generalizing ys m c with
  | nil => cases p; simp
  | @step b w s rs a k hw _ witness ih =>
    have le := shortage_le (k := k) p witness
    have mono := Nat.mul_le_mul_right m hw
    have gap := Nat.mul_le_mul_left (w-b) le
    rw [Nat.sub_mul w b m] at gap
    cases p with
    | keep _ q _ => have := ih q; omega
    | drop _ q _ =>
      have := ih q
      rw [Nat.mul_succ, Nat.mul_succ] at gap mono
      rw [Nat.mul_succ]
      omega

private theorem Plan.peak (p : Plan e t xs true b rs ys m c) :
    m = 0 ∨ ∃ i, i ≤ e+t ∧
      depth e t i xs + m ≤ demand i (rs.map Prod.fst) := by
  rcases p.admit.invariant.2 with h | ⟨i,hi,tight,eq⟩
  · exact Or.inl h.2
  · exact Or.inr ⟨i,hi,by rw [eq i (Int.le_refl i),tight]; exact Nat.le_refl _⟩

private theorem telescope {w : Nat} (hw : b ≤ w) (k : Nat) :
    a + (w-b)*k + b*k = a + w*k := by
  rw [Nat.add_assoc, Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right k hw)]

theorem Plan.tight_bound (p : Plan e t xs true b rs ys m c) :
    ∃ a, LossBound e t xs b rs a ∧ a + b*m = c := by
  induction p with
  | nil => exact ⟨0,.nil,by simp⟩
  | keep hw q ok ih =>
    obtain ⟨a,h,eq⟩ := ih
    exact ⟨_,h.step hw (q.keep hw ok).peak, (telescope hw _).trans eq⟩
  | drop hw q no ih =>
    obtain ⟨a,h,eq⟩ := ih
    exact ⟨_,h.step hw (q.drop hw no).peak,by
      rw [telescope hw, Nat.mul_succ, ← Nat.add_assoc, eq]⟩

/-- A feasible history is optimal exactly when split witnesses certify
its entire loss. This includes histories with different tie decisions. -/
theorem Plan.optimal_iff_certificate (p : Plan e t xs false 0 rs ys m c) :
    (∀ zs k d, Plan e t xs false 0 rs zs k d → c ≤ d) ↔
      LossBound e t xs 0 rs c := by
  constructor
  · intro best
    obtain ⟨zs,k,d,g⟩ := p.greedy_exists
    have relax : ∀ {b rs zs k d}, Plan e t xs true b rs zs k d →
        Plan e t xs false b rs zs k d := by
      intro b l z n v q
      induction q with
      | nil => exact .nil
      | keep hw _ ok ih => exact ih.keep hw ok
      | drop hw _ _ ih => exact ih.drop hw (by simp)
    obtain ⟨a,h,eq⟩ := g.tight_bound
    have same : c = d := Nat.le_antisymm (best _ _ _ (relax g)) (g.optimal p)
    simpa [same, show a = d by simpa using eq] using h
  · intro bound zs k d q
    simpa using bound.sound q

end Pebbling.Layer.Stable
