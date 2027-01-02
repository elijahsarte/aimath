import IntegralTransport
import BalanceExact
namespace Pebbling.Transport
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]

abbrev Node (V : Type*) := Option V ⊕ Option V
abbrev src : Node V := .inl none
abbrev dst : Node V := .inr none
abbrev enter (v : V) : Node V := .inl (some v)
abbrev leave (v : V) : Node V := .inr (some v)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (K L : Config V) (A : Finset V)

def capacity : Node V → Node V → ℤ
  | .inl none, .inr (some j) => K j
  | .inl (some i), .inr (some j) => if i = j then L i else 0
  | .inl (some i), .inr none => if i ∈ A then 2 else 0
  | .inr (some i), .inl (some j) => if G.Adj i j then 2 else 0
  | _, _ => 0

theorem positive (u v : Node V) : 0 ≤ capacity G K L A u v := by
  rcases u with (_|i)|(_|i) <;> rcases v with (_|j)|(_|j) <;>
    simp [capacity] <;> split <;> simp

variable [Fintype V]

omit [DecidableEq V] in
theorem node_sum (f : Node V → ℤ) :
    (∑ u,f u) = f src + (∑ i,f (enter i)) + (f dst + ∑ i,f (leave i)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_option]

end Pebbling.Transport
#print axioms Pebbling.Transport.node_sum
