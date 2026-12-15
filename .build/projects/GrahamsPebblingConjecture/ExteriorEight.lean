import ExteriorHeight
import ChainExact
namespace Pebbling
open Finset SimpleGraph

def eightMask (x : Fin 8) := [30,97,65,129,129,66,166,88].getD x.val 0
def eightEdge (x y : Fin 8) := (eightMask x).testBit y.val = true
instance eightDec : DecidableRel eightEdge := by
  unfold eightEdge
  infer_instance

def exteriorEight : SimpleGraph (Fin 8) where
  Adj := eightEdge
  symm := ⟨show ∀ i j, eightEdge i j → eightEdge j i by decide⟩
  loopless := ⟨show ∀ i, ¬ eightEdge i i by decide⟩

local instance : DecidableRel exteriorEight.Adj := eightDec

def eightRank (x : Fin 8) := [0,2,1,0,0,2,1,0].getD x.val 0

set_option synthInstance.maxSize 4096 in
theorem eight_chain : ExteriorChain 2 exteriorEight 0 := by
  apply ExitRank.chain (h := eightRank)
  unfold ExitRank
  decide

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem eight_not_one : ¬ ExteriorChain 1 exteriorEight 0 := by
  rw [ExteriorChain.one]
  unfold ExteriorTest SafePair forcedExits
  simp only [mem_filter,mem_univ,true_and]
  decide

theorem eight_root (C : Config (Fin 8)) (big : 8 ≤ ∑ z,C z) :
    Solvable exteriorEight C 0 := eight_chain.base C big

end Pebbling
#print axioms Pebbling.eight_chain
#print axioms Pebbling.eight_not_one
#print axioms Pebbling.eight_root
