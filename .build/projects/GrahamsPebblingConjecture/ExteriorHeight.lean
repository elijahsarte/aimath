import ExteriorRank
namespace Pebbling
open Finset SimpleGraph
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {H : SimpleGraph I} {t : I} {k : ℕ}

theorem ExteriorChain.rank (chain : ExteriorChain k H t) : ∃ h, ExitRank H t k h := by
  induction k generalizing I with
  | zero =>
    rw [ExteriorChain] at chain
    refine ⟨fun _ => 0,rfl,fun _ => le_rfl,?_⟩
    intro i ne far
    obtain ⟨a,b,z⟩ := chain i ne far
    exact ⟨fun _ => ⟨a,b,rfl,rfl,z⟩,fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ k ih =>
    rw [ExteriorChain] at chain
    obtain ⟨S,ht,via,reach,core⟩ := chain
    obtain ⟨g,rank⟩ := ih core
    let f (x : I) := if hx : x ∈ S then g ⟨x,hx⟩ else k+1
    have inside (x : S) : f x = g x := by simp [f,x.property]
    have outside (x : I) (hx : x ∉ S) : f x = k+1 := by simp [f,hx]
    refine ⟨f,(inside ⟨t,ht⟩).trans rank.1,?_,?_⟩
    · intro i
      by_cases hi : i ∈ S
      · exact (inside ⟨i,hi⟩).le.trans ((rank.2.1 _).trans (Nat.le_succ _))
      exact (outside i hi).le
    intro i ne far
    by_cases hi : i ∈ S
    · let x : S := ⟨i,hi⟩
      have row := rank.2.2 x (fun eq => ne (congrArg Subtype.val eq)) far
      have same : f i = g x := inside x
      rw [same]
      constructor
      · intro zero
        obtain ⟨a,b,ha,hb,d,u,v,w,y⟩ := row.1 zero
        exact ⟨a,b,(inside a).trans ha,(inside b).trans hb,fun e => d (Subtype.ext e),u,v,w,y⟩
      intro pos
      obtain ⟨a,j,ha,hj,e,v,w⟩ := row.2 pos
      exact ⟨a,j,(inside a).trans ha,(inside j).trans_lt hj,e,v,w⟩
    rw [outside i hi]
    obtain ⟨a,ha,e,v⟩ := via i (mem_compl.mpr hi) far
    obtain ⟨j,hj,w⟩ := reach i hi
    exact ⟨fun h => (Nat.succ_ne_zero _ h).elim,fun _ =>
      ⟨a,j,outside a (mem_compl.mp ha),(inside ⟨j,hj⟩).trans_lt
        (Nat.lt_succ_of_le (rank.2.1 _)),e,v,w⟩⟩

theorem chain_iff_rank : ExteriorChain k H t ↔ ∃ h, ExitRank H t k h :=
  ⟨ExteriorChain.rank,fun ⟨_,c⟩ => c.chain⟩

end Pebbling
#print axioms Pebbling.ExteriorChain.rank
#print axioms Pebbling.chain_iff_rank
