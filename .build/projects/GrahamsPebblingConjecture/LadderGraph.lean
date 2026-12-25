import ExteriorHeight

namespace Pebbling.Ladder
open SimpleGraph
abbrev Vertex (k : ℕ) := Option (Fin (k+2) ⊕ Fin (k+1))
variable {k : ℕ}

def link (i : Fin (k+1)) (a : Fin (k+2)) :=
  a.val = i.val ∨ a.val+1 = i.val ∨ (i.val = k ∧ a.val = k+1)

def edges : Vertex k → Vertex k → Prop
  | none, some (.inl _) => True
  | some (.inl _), none => True
  | some (.inr i), some (.inl a) => link i a
  | some (.inl a), some (.inr i) => link i a
  | some (.inr i), some (.inr j) => i.val+1 = j.val ∨ j.val+1 = i.val
  | _, _ => False

def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj := edges
  symm := ⟨by
    rintro (_|⟨a|i⟩) (_|⟨b|j⟩) <;> simp [edges,or_comm]⟩
  loopless := ⟨by rintro (_|⟨a|i⟩) <;> simp [edges]⟩

def depth : Vertex k → ℕ
  | none => 0
  | some (.inl a) => k-a.val
  | some (.inr i) => k-i.val

theorem ranks (k : ℕ) : ExitRank (graph k) none k depth := by
  refine ⟨rfl,?_,?_⟩
  · rintro (_|⟨a|i⟩) <;> simp [depth]
  rintro (_|⟨a|i⟩) ne far
  · exact (ne rfl).elim
  · exact (far trivial).elim
  change (k-i.val = 0 → _) ∧ (0 < k-i.val → _)
  constructor
  · intro last
    refine ⟨some (.inl ⟨k,by omega⟩),some (.inl ⟨k+1,by omega⟩),?_,?_,?_,
      trivial,trivial,?_,?_⟩
    all_goals simp [graph,edges,link,depth,Fin.ext_iff]
    all_goals omega
  intro before
  refine ⟨some (.inl ⟨i.val,by omega⟩),some (.inr ⟨i.val+1,by omega⟩),
    rfl,?_,Or.inl rfl,trivial,Or.inl rfl⟩
  simp [depth]
  omega

end Pebbling.Ladder
#print axioms Pebbling.Ladder.ranks
