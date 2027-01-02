import StarQuota

namespace Pebbling.Layer
open Pebbling.Clique
variable {ws : List Nat} {extra : Nat}

/-- A donor can pay its sweep loss by routing pairs at its own target. -/
theorem Fiber.route (f : Fiber ws extra) :
    ∃ u, f.delivers u ∧ f.mass ≤ sent f.flat + (extremal ws (u/2) + (extra+1)) := by
  suffices ∀ d u, f.mass ≤ u+d → f.delivers u →
      ∃ v, f.delivers v ∧ f.mass ≤ sent f.flat + (extremal ws (v/2) + (extra+1)) by
    exact this f.mass f.target (by omega)
      ⟨f.outer :: f.inner.reverse, by rw [List.cons_append]; exact .stop _⟩
  intro d
  induction d with
  | zero =>
    intro u h p
    have := growth ws (a := 0) (b := u/2) (by omega)
    exact ⟨u,p,by omega⟩
  | succ d ih =>
    intro u h p
    rcases double_or_sweep f.inner f.valid f.outer f.target (u/2) with ⟨y,v,r,b⟩ | loss
    · exact ih v (by omega) ⟨y,r⟩
    rw [f.shape,f.width] at loss
    rw [← f.flat_sum]
    exact ⟨u,p,loss⟩

/-- Two alternative plays on the same donors. The inequality charges
only the part of donor mass lost when choosing the gather play. -/
theorem route_or_gather (fs : List (Fiber ws extra)) (a : Pile)
    (shape : ∀ f ∈ fs, f.flat.length = a.length) :
    ∃ us z, ParallelPlay fs us ∧ Gather a (fs.map Fiber.flat) z ∧
      z.length = a.length ∧
      a.sum + (fs.map Fiber.mass).sum + extremal ws 0 ≤
        z.sum + fs.length * (extremal ws 0 + (extra+1)) + extremal ws (sent us) := by
  induction fs generalizing a with
  | nil => exact ⟨[],a,.nil,.done a,rfl,by simp [sent]⟩
  | cons f fs ih =>
    obtain ⟨u,p,h⟩ := f.route
    obtain ⟨c,s⟩ := sweep_exists (shape f (by simp)).symm
    obtain ⟨us,z,r,g,l,b⟩ := ih c
      (fun x hx => (shape x (by simp [hx])).trans s.bound.1.symm)
    refine ⟨u::us,z,.cons p r,.step s g,l.trans s.bound.1,?_⟩
    rw [s.exact_mass] at b
    have := concentrate ws (u/2) (sent us)
    simp only [sent,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- For n donors the budget is 2 P(q) + (n-1) P(1), where P is
the rooted single-copy threshold and q = k+1. -/
theorem pooled_star (a : Fiber ws extra) (fs : List (Fiber ws extra)) (k : Nat)
    (shape : ∀ f ∈ fs, f.flat.length = a.flat.length)
    (large : 2*(extremal ws k + (extra+1)) +
        (fs.length-1)*(extremal ws 0 + (extra+1)) ≤ a.mass + (fs.map Fiber.mass).sum) :
    (∃ us, ParallelPlay fs us ∧ k+1 ≤ sent us) ∨
      ∃ f : Fiber ws extra, Gather a.flat (fs.map Fiber.flat) f.flat ∧
        ∃ u, f.delivers u ∧ k+1 ≤ u := by
  obtain ⟨us,z,r,g,l,b⟩ := route_or_gather fs a.flat shape
  by_cases h : k+1 ≤ sent us
  · exact .inl ⟨us,r,h⟩
  have mono := growth ws (a := sent us) (b := k) (by omega)
  have count := Nat.mul_le_mul_right (extremal ws 0 + (extra+1))
    (show fs.length ≤ (fs.length-1)+1 by omega)
  rw [Nat.succ_mul] at count
  obtain ⟨f,rfl⟩ := a.unpack z l
  rw [a.flat_sum,f.flat_sum] at b
  have enough : extremal ws k + (extra+1) ≤ f.mass := by omega
  obtain ⟨y,u,p,hu⟩ := wide_quota_play f.valid f.outer f.target k
    (by rw [f.shape,f.width]; exact enough)
  exact .inr ⟨f,g,u,⟨y,p⟩,hu⟩

end Pebbling.Layer
