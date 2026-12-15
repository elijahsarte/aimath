import ExteriorExact
namespace Pebbling
open Finset SimpleGraph

def sevenMask (x : Fin 7) := [120,112,104,21,11,7,7].getD x.val 0

def sevenEdge (x y : Fin 7) := (sevenMask x).testBit y.val = true

instance sevenDec : DecidableRel sevenEdge := by
  unfold sevenEdge
  infer_instance

def exteriorSeven : SimpleGraph (Fin 7) where
  Adj := sevenEdge
  symm := ⟨show ∀ i j, sevenEdge i j → sevenEdge j i by decide⟩
  loopless := ⟨show ∀ i, ¬ sevenEdge i i by decide⟩

local instance : DecidableRel exteriorSeven.Adj := sevenDec

theorem seven_not_two : ¬ TwoWays exteriorSeven 1 := by
  intro h
  obtain ⟨a,b,ne,x,y,u,v⟩ := h 3 (by decide) (by decide)
  have unique : ∀ i, exteriorSeven.Adj 1 i → exteriorSeven.Adj i 3 → i = 4 := by decide
  exact ne ((unique a x u).trans (unique b y v).symm)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem seven_test : ∀ t, ExteriorTest exteriorSeven t (forcedExits exteriorSeven t) := by
  unfold ExteriorTest SafePair forcedExits
  simp only [mem_filter,mem_univ,true_and]
  decide

theorem seven_exact : HasPebblingNumber exteriorSeven 7 :=
  exterior_exact seven_test

theorem seven_square : HasPebblingNumber (exteriorSeven □ exteriorSeven) 49 :=
  exterior_product_exact seven_test seven_test

end Pebbling
#print axioms Pebbling.seven_not_two
#print axioms Pebbling.seven_test
#print axioms Pebbling.seven_exact
#print axioms Pebbling.seven_square
