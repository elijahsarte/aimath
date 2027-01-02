module

public import Goodman.Global.RotationalFibers

@[expose] public section
noncomputable section

namespace Goodman

/-- The number of complete disjoint nonzero power fibers in any one
    value fiber is bounded by valence divided by the power. -/
theorem power_fiber_count {p m k : ℕ} {f : ℂ → ℂ} (hm : 0 < m)
    (hv : AtMostValent p f) (u : Fin k → ℂ) (hi : Function.Injective u)
    (hu : ∀ i, u i ≠ 0 ∧ ‖u i‖ < 1) (w : ℂ)
    (he : ∀ i z, z^m = u i → f z = w) : k*m ≤ p := by
  classical
  choose a haI ha using (fun i => power_fiber_disk m hm (hu i).1 (hu i).2)
  let v : Fin k × Fin m → ℂ := fun ij => a ij.1 ij.2
  have hvI : Function.Injective v := by
    intro x y hxy
    rcases x with ⟨i,j⟩
    rcases y with ⟨l,n⟩
    have hxy' : a i j = a l n := hxy
    have hpow : u i = u l := by
      rw [← (ha i j).2, ← (ha l n).2, hxy']
    have hil := hi hpow
    subst l
    have hjn := haI i hxy'
    subst n
    rfl
  by_contra hn
  have hsize : p+1 ≤ k*m := by omega
  let e : (Fin k × Fin m) ≃ Fin (k*m) := Fintype.equivFinOfCardEq (by simp)
  let j : Fin (p+1) → Fin (k*m) := Fin.castLE hsize
  have hj : Function.Injective j := by
    intro x y hxy
    exact Fin.ext (congrArg (fun l : Fin (k*m) => l.val) hxy)
  apply hv w (v ∘ e.symm ∘ j)
  · intro i
    exact (ha (e.symm (j i)).1 (e.symm (j i)).2).1
  · intro i
    exact he (e.symm (j i)).1 _ (ha (e.symm (j i)).1 (e.symm (j i)).2).2
  · exact hvI.comp (e.symm.injective.comp hj)

/-- For an arbitrary two-residue function, the zero set of B is
    constrained by the fibers of A, without any degree assumption. -/
theorem residue_zero_fiber_count {p m k l : ℕ} (hm : 0 < m) (A B : ℂ → ℂ)
    (hv : AtMostValent p (fun z => A (z^m)+z^l*B (z^m)))
    (u : Fin k → ℂ) (hi : Function.Injective u)
    (hu : ∀ i, u i ≠ 0 ∧ ‖u i‖ < 1) (w : ℂ)
    (hB : ∀ i, B (u i) = 0) (hA : ∀ i, A (u i) = w) : k*m ≤ p := by
  apply power_fiber_count hm hv u hi hu w
  intro i z hz
  simp [hz, hB i, hA i]

end Goodman
end
end
