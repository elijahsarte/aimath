import CrossAllocation
namespace Pebbling
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t z : V}

theorem cross_concentrate [Fintype V] (D A B C R : Config V)
    (u x b e d l h Z k₀ : ℕ)
    (stock : pile z Z + A + B + C + R ≤ D)
    (budget : (∑ v, D v) ≤ Z+u+3*e+2*d+2*l+h+4*k₀)
    (size : e+d+2*l+h ≤ b)
    (double : 2*(e+d) ≤ x)
    (indep : 2*(d+h) ≤ x)
    (room : e+2*d+2*l+h+2 ≤ x+b)
    (cheap : Produces G R (pile t k₀))
    (first : FuelOffer G t z 2 A e)
    (second : FuelOffer G t z 4 B (u+d+l))
    (third : FuelOffer G t z 6 C h)
    (pureFuel : ∀ r, Produces G (pile z (8*r)) (pile t r)) :
    ∃ k, Produces G D (pile t k) ∧
      (∑ v,D v) ≤ max (1+u+x+b+4*k) (7+8*k) ∧
      ((∑ v,D v) ≤ 1+u+x+b+4*k ∨ 2*(∑ v,D v) ≤ Z+7+8*k) := by
  let i := min e (Z/2)
  let j := min (u+d+l) ((Z-2*i)/4)
  let q := min h ((Z-2*i-4*j)/6)
  let r := (Z-2*i-4*j-6*q)/8
  obtain ⟨fuel,phase⟩ := cross_phase_choice u e d l h Z
  have paid : 2*i+4*j+6*q+8*r ≤ Z := fuel
  have bound := cross_phases u x b e d l h Z (i+j+q+r) size double indep room (by
    rcases phase with h1 | h2 | h3 | h4
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inl ⟨q,h3⟩))
    · exact .inr (.inr (.inr ⟨r,h4⟩)))
  have concentration : (∑ v,D v) ≤ 1+u+x+b+4*(i+j+q+r+k₀) ∨
      2*(∑ v,D v) ≤ Z+7+8*(i+j+q+r+k₀) := by
    change Z ≤ 2*(i+j+q+r)+1 ∨ Z+2*e ≤ 4*(i+j+q+r)+3 ∨
      (i+j+q+r = e+u+d+l+q ∧ Z ≤ 2*e+4*(u+d+l)+6*q+5) ∨
      (i+j+q+r = e+u+d+l+h+r ∧ Z ≤ 2*e+4*(u+d+l)+6*h+8*r+7) at phase
    rcases phase with h1 | h2 | h3 | h4 <;> omega
  refine ⟨i+j+q+r+k₀, ?_, by omega, concentration⟩
  have hit := ((((first i (min_le_left ..)).add (second j (min_le_left ..))).add
    (third q (min_le_left ..))).add (pureFuel r)).add cheap
  rw [fuel_join, fuel_join, fuel_join, fuel_join] at hit
  refine (Produces.of_le (le_trans ?_ stock)).trans hit
  intro v
  simp only [Pi.add_apply, pile]
  split <;> omega
end Pebbling
#print axioms Pebbling.cross_concentrate
