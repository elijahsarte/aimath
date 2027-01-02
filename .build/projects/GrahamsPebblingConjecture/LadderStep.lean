import LadderGraph
namespace Pebbling.Ladder
variable {k m : ℕ} {h : Vertex k → ℕ}

abbrev far (i : Fin (k+1)) : Vertex k := some (.inr i)
abbrev gate (i : Fin (k+1)) : Vertex k := some (.inl ⟨i.val,by omega⟩)

theorem force_step (cert : ExitRank (graph k) none m h)
    (i : Fin (k+1)) (lt : i.val < k)
    (prev : ∀ j : Fin (k+1), j.val+1 = i.val →
      h (far i) < h (far j) ∧ h (far j) = h (gate j)) :
    h (far ⟨i.val+1,by omega⟩) < h (far i) ∧ h (far i) = h (gate i) := by
  have row := cert.2.2 (far i) (by simp [far]) (by simp [far,graph,edges])
  have only (a : Vertex k) (ha : h a ≤ h (far i)) (e : (graph k).Adj (far i) a)
      (g : (graph k).Adj a none) : a = gate i := by
    rcases a with _|⟨a|x⟩
    · exact False.elim g
    · change link i a at e
      rcases e with same|before|last
      · simp [gate,Fin.ext_iff,same]
      · let j : Fin (k+1) := ⟨a.val,by omega⟩
        have bad := prev j before
        change h (gate j) ≤ _ at ha
        omega
      omega
    exact False.elim g
  have pos : 0 < h (far i) := by
    by_contra! small
    obtain ⟨a,b,ha,hb,d,e,f,u,v⟩ := row.1 (by omega)
    exact d ((only a (by omega) u.symm e.symm).trans (only b (by omega) v.symm f.symm).symm)
  obtain ⟨a,x,ha,hx,u,v,e⟩ := row.2 pos
  have eq := only a ha.le u v
  subst a
  refine ⟨?_,ha.symm⟩
  rcases x with _|⟨b|j⟩
  · exact False.elim e
  · have z := only (some (.inl b)) hx.le e trivial
    rw [z] at hx
    omega
  change i.val+1 = j.val ∨ j.val+1 = i.val at e
  rcases e with f|b
  · have id : (⟨i.val+1,by omega⟩ : Fin (k+1)) = j := Fin.ext f
    rw [id]; exact hx
  exact (Nat.lt_asymm hx (prev j b).1).elim

end Pebbling.Ladder
#print axioms Pebbling.Ladder.force_step
