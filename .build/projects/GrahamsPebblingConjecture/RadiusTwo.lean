import CliqueProduct

namespace Pebbling.RadiusTwo
open Pebbling.Clique

/-- Sum of the rounded-up halves. -/
def charge (a : Pile) := a.sum - sent a

theorem rounding (a : Pile) :
    sent a ≤ a.sum ∧ charge a ≤ a.sum ∧ charge a ≤ sent a + a.length := by
  unfold charge sent
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.sum_cons,List.map_cons,List.length_cons]
    omega

/-- Reserve one far pair with two distinct exits. The prefix of the
routing may choose any legal exit for each remaining pair. -/
theorem last_pair (x y : Nat) (rest : Pile) :
    ∃ z, (z = (x+1)::y::rest ∨ z = x::(y+1)::rest) ∧
      x+y+rest.sum+1 ≤ 2*sent z + rest.length+1 := by
  have h := rounding rest
  unfold charge sent at h
  by_cases odd : x%2 = 1
  · refine ⟨_,Or.inl rfl,?_⟩
    simp only [sent,List.sum_cons,List.map_cons]
    omega
  · refine ⟨_,Or.inr rfl,?_⟩
    simp only [sent,List.sum_cons,List.map_cons]
    omega

/-- 'finish' records the two possible last moves after routing all
but one far pair. Middle vertices are ordered with the two exits first. -/
theorem even_quota (far mid : Pile) (t k : Nat) (win : Nat → Prop)
    (direct : win (t + sent mid))
    (finish : 0 < sent far → ∃ (x y : Nat) (rest : Pile),
      rest.length + 2 = mid.length ∧
      x+y+rest.sum+1 = mid.sum + sent far ∧
      ∀ z, (z = (x+1)::y::rest ∨ z = x::(y+1)::rest) → win (t + sent z))
    (large : far.length + mid.length + 1 + 4*k <
      charge far + charge mid + (t+1)/2) :
    ∃ u, win u ∧ 2*k+2 ≤ u := by
  have hf := rounding far
  have hm := rounding mid
  by_cases pos : 0 < sent far
  · obtain ⟨x,y,r,l,s,w⟩ := finish pos
    obtain ⟨z,e,b⟩ := last_pair x y r
    exact ⟨_,w z e,by omega⟩
  · exact ⟨_,direct,by omega⟩

theorem donor_bound (far mid : Pile) (t u : Nat)
    (attain : ∀ k, far.length + mid.length + 1 + 4*k <
      charge far + charge mid + (t+1)/2 → 2*k+2 ≤ u) :
    charge (t :: (far ++ mid)) ≤ far.length + mid.length + 1 + 4*(u/2) := by
  have h := attain (u/2)
  have f := rounding far
  have m := rounding mid
  simp only [charge,sent,List.sum_cons,List.map_cons,List.map_append,List.sum_append] at *
  omega

/-- An output function records attainable local deliveries. A charge
bound on every donor lets the home copy use the ordinary mass bound. -/
theorem collect (out : Pile → Nat) (N : Nat)
    (strong : ∀ b, b.length = N → charge b ≤ N + 4*(out b / 2))
    (a : Pile) (ds : List Pile) (len : a.length = N)
    (shape : ∀ b ∈ ds, b.length = N) :
    ∃ z, Gather a ds z ∧ z.length = N ∧
      a.sum + mass ds ≤ z.sum + ds.length*N + 4*sent (ds.map out) := by
  induction ds generalizing a with
  | nil => exact ⟨a,.done a,len,by simp [mass,sent]⟩
  | cons b ds ih =>
    have lb := shape b (by simp)
    obtain ⟨c,s⟩ := sweep_exists (len.trans lb.symm)
    obtain ⟨z,g,l,h⟩ := ih c (s.bound.1.trans len) (fun x hx => shape x (by simp [hx]))
    refine ⟨z,.step s g,l,?_⟩
    have loss := strong b lb
    rw [s.exact_mass] at h
    unfold charge at loss
    simp only [mass,sent,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem third_star (out : Pile → Nat) (N k : Nat)
    (ordinary : ∀ b, b.length = N → N + 4*k ≤ b.sum → k+1 ≤ out b)
    (strong : ∀ b, b.length = N → charge b ≤ N + 4*(out b / 2))
    (a : Pile) (ds : List Pile) (len : a.length = N)
    (shape : ∀ b ∈ ds, b.length = N)
    (large : (ds.length+1)*N + 8*k ≤ a.sum + mass ds) :
    k+1 ≤ sent (ds.map out) ∨ ∃ z, Gather a ds z ∧ k+1 ≤ out z := by
  obtain ⟨z,g,l,h⟩ := collect out N strong a ds len shape
  rw [Nat.succ_mul] at large
  by_cases p : k+1 ≤ sent (ds.map out)
  · exact Or.inl p
  · exact Or.inr ⟨z,g,ordinary z l (by omega)⟩

end Pebbling.RadiusTwo
