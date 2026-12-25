import LayerCapacity
import CliqueProduct

/-! Rooted product certificates for complete layers times a universal vertex.
The same target-first order is used in every copy. -/
namespace Pebbling.Layer
open Pebbling.Clique

variable {ws : List Nat} {extra : Nat}

def Fiber.flat (f : Fiber ws extra) : Pile :=
  f.target :: (f.inner.flatten ++ f.outer)

private theorem splitRows (r : Rows) (valid : [] ∉ r) (m : Nat)
    (z : Pile) (len : z.length = r.flatten.length + m) :
    ∃ s : Rows, ∃ x : Pile, s.map List.length = r.map List.length ∧
      [] ∉ s ∧ x.length = m ∧ s.flatten ++ x = z := by
  induction r generalizing z with
  | nil => exact ⟨[], z, rfl, by simp, by simpa using len, rfl⟩
  | cons a r ih =>
    simp only [List.mem_cons, not_or] at valid
    simp only [List.flatten_cons, List.length_append] at len
    obtain ⟨s,x,shape,v,w,e⟩ := ih valid.2 (z.drop a.length)
      (by rw [List.length_drop]; omega)
    have take : (z.take a.length).length = a.length := by
      rw [List.length_take]; omega
    refine ⟨z.take a.length :: s,x,by simp [take,shape],?_,w,?_⟩
    · simp only [List.mem_cons,not_or]
      refine ⟨fun h => valid.1 ?_,v⟩
      symm
      rw [← List.length_eq_zero_iff, ← take, ← h]
      rfl
    · rw [List.flatten_cons,List.append_assoc,e,List.take_append_drop]

theorem Fiber.unpack (f : Fiber ws extra) (z : Pile) (len : z.length = f.flat.length) :
    ∃ g : Fiber ws extra, g.flat = z := by
  cases z with
  | nil => simp [flat] at len
  | cons t z =>
    simp only [flat,List.length_cons,List.length_append,Nat.succ.injEq] at len
    obtain ⟨s,x,h,v,w,e⟩ := splitRows f.inner f.valid f.outer.length z len
    exact ⟨⟨s,x,t,h.trans f.shape,w.trans f.width,v⟩,congrArg (t :: ·) e⟩

theorem Fiber.flat_sum (f : Fiber ws extra) : f.flat.sum = f.mass := by
  have aux (r : Rows) : r.flatten.sum = stock r 0 := by
    induction r <;> simp_all [stock,List.sum_append]
  rw [flat,List.sum_cons,List.sum_append,aux,Fiber.mass]
  omega

/-- The witness includes the local play after gathering, or the donor
play and enough final stock for q consecutive matching moves. -/
def StarWin (a : Fiber ws extra) (ds : List Pile) (q : Nat) : Prop :=
  (∃ b ∈ ds, ∃ f : Fiber ws extra, f.flat = b ∧
    ∃ u, f.delivers u ∧ 2*q ≤ u) ∨
  (∃ f : Fiber ws extra, Gather a.flat ds f.flat ∧
    ∃ u, f.delivers u ∧ q ≤ u)

theorem star_quota (a : Fiber ws extra) (ds : List Pile) (k : Nat)
    (shape : ∀ b ∈ ds, b.length = a.flat.length)
    (large : (ds.length+1)*(extremal ws k + (extra+1)) ≤ a.mass + Clique.mass ds) :
    StarWin a ds (k+1) := by
  let double := fun b : Pile => ∃ f : Fiber ws extra, f.flat = b ∧
    ∃ u, f.delivers u ∧ 2*(k+1) ≤ u
  rw [← a.flat_sum] at large
  have alt (b) (hb : b ∈ ds) : double b ∨ b.sum ≤ sent b + (extremal ws k + (extra+1)) := by
    obtain ⟨f,rfl⟩ := a.unpack b (shape b hb)
    rcases double_or_sweep f.inner f.valid f.outer f.target k with ⟨y,u,p,h⟩ | loss
    · exact .inl ⟨f,rfl,u,⟨y,p⟩,h⟩
    · rw [f.shape,f.width] at loss
      exact .inr loss
  rcases quota_product a.flat ds _ double shape alt large with win | ⟨z,g,l,h⟩
  · exact Or.inl win
  obtain ⟨f,rfl⟩ := a.unpack z l
  rw [f.flat_sum] at h
  obtain ⟨y,u,p,hu⟩ := wide_quota_play f.valid f.outer f.target k
    (by rw [f.shape,f.width]; exact h)
  exact Or.inr ⟨f,g,u,⟨y,p⟩,hu⟩

end Pebbling.Layer

namespace Pebbling.Layer

/-- At width at most two the distance branch always dominates. -/
theorem narrow_cost (ws : List Nat) (small : ∀ w ∈ ws, w ≤ 2) (k : Nat) :
    extremal ws k + 1 = 2^(ws.length+1) * (k+1) := by
  induction ws generalizing k with
  | nil => simp [extremal]; omega
  | cons w ws ih =>
    have hw := small w (by simp)
    have g := growth ws (show k ≤ 2*k+1 by omega)
    rw [extremal, Nat.max_eq_right (by omega), ih (fun v hv => small v (by simp [hv])),
      List.length_cons, Nat.pow_succ 2 (ws.length+1), Nat.mul_assoc]
    congr 1

theorem narrow_two (ws : List Nat) (small : ∀ w ∈ ws, w ≤ 2)
    (a : Fiber ws 0) (b : List Nat) (k : Nat) (shape : b.length = a.flat.length)
    (large : 2^(ws.length+2)*(k+1) ≤ a.mass + b.sum) :
    StarWin a [b] (k+1) := by
  apply star_quota a [b] k (by simpa using shape)
  rw [narrow_cost ws small, List.length_singleton]
  rw [Nat.pow_succ 2 (ws.length+1), Nat.mul_comm _ 2, Nat.mul_assoc] at large
  simpa [Clique.mass] using large

end Pebbling.Layer
