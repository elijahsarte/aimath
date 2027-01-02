import CrossExact
namespace Pebbling
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t z : V}

theorem odd_allocate [Fintype V] (D A B C R : Config V)
    (u x b e d l h Z k₀ : ℕ)
    (stock : pile z Z + A + B + C + R ≤ D)
    (large : 8 ≤ 2+u+x+b)
    (budget : 2+u+x+b < (Z+1)/2+u+2*e+d+2*l+h)
    (size : e+d+2*l+h ≤ b)
    (double : 2*(e+d) ≤ x)
    (indep : 2*(d+h) ≤ x)
    (room : e+2*d+2*l+h+2 ≤ x+b)
    (cheap : Produces G R (pile t k₀))
    (first : FuelOffer G t z 2 A e)
    (second : FuelOffer G t z 4 B (u+d+l))
    (third : FuelOffer G t z 6 C h)
    (pureFuel : ∀ r, Produces G (pile z (8*r)) (pile t r)) :
    Produces G D (pile t 2) := by
  let i := min e (Z/2)
  let j := min (u+d+l) ((Z-2*i)/4)
  let q := min h ((Z-2*i-4*j)/6)
  let r := (Z-2*i-4*j-6*q)/8
  obtain ⟨fuel,phase⟩ := cross_phase_choice u e d l h Z
  have paid : 2*i+4*j+6*q+8*r ≤ Z := fuel
  have enough : 2 ≤ i+j+q+r+k₀ := by
    change Z ≤ 2*(i+j+q+r)+1 ∨ Z+2*e ≤ 4*(i+j+q+r)+3 ∨
      (i+j+q+r = e+u+d+l+q ∧ Z ≤ 2*e+4*(u+d+l)+6*q+5) ∨
      (i+j+q+r = e+u+d+l+h+r ∧ Z ≤ 2*e+4*(u+d+l)+6*h+8*r+7) at phase
    rcases phase with h1 | h2 | h3 | h4 <;> omega
  have hit := ((((first i (min_le_left ..)).add (second j (min_le_left ..))).add
    (third q (min_le_left ..))).add (pureFuel r)).add cheap
  rw [fuel_join, fuel_join, fuel_join, fuel_join] at hit
  refine (Produces.of_le (le_trans ?_ stock)).trans (hit.trans (Produces.of_le ?_))
  · intro v
    simp only [Pi.add_apply, pile]
    split <;> omega
  intro v
  simp only [pile]
  split <;> omega
end Pebbling
#print axioms Pebbling.odd_allocate
