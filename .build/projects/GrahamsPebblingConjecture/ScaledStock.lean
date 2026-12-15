import ScaledSweep
import SupportedStock
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

variable [Fintype V] [Fintype I]

namespace Row.Frame
variable (f : Frame H t)

theorem scaled_stock (ok : supported G univ)
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t)) :
    3*(∑ x, f.weight (fun z => C (x,z))) + 12 ≤
      12*p+9*Fintype.card V+∑ x, f.price (fun z => C (x,z)) := by
  let D (x : V) (l : I) := C (x,l)
  obtain ⟨Q,hit,cost⟩ := f.scaled_sweep univ ok D
  unfold pack at hit
  have low : (∑ x, Q x) < p := by
    by_contra! large
    have mapped := hit.map (boxProdComm H G).toHom
    change Produces (G □ H) (pushConfig Prod.swap _) (pushConfig Prod.swap _) at mapped
    have src : pushConfig Prod.swap (∑ x, layer x (D x)) = C := by
      ext ⟨x,l⟩
      simp [pushConfig,pile,layer,D,Finset.sum_apply,Fintype.sum_prod_type,ite_and]
    have dst : pushConfig Prod.swap (∑ x, pile (t,x) (Q x)) = layer t Q := by
      rw [push_sum]
      ext ⟨x,l⟩
      simp only [push_pile,Finset.sum_apply]
      by_cases eq : l = t <;> simp [pile,layer,eq]
    rw [src,dst] at mapped
    have final := (base Q large).layer H t
    rw [layer_pile] at final
    exact fail (mapped.trans final)
  rw [card_univ] at cost
  change 3*(∑ x, f.weight (D x)) + 12 ≤ 12*p+9*Fintype.card V+∑ x, f.price (D x)
  omega

end Row.Frame
end Pebbling
#print axioms Pebbling.Row.Frame.scaled_stock
