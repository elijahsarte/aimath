import CrossPacking
namespace Pebbling
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t z : V}

def packets (S : Finset V) (a : ℕ) : Config V := ∑ i ∈ S, pile i a

theorem packets_drop {i : V} {S : Finset V} (hi : i ∈ S) (a : ℕ) :
    pile i a + packets (S.erase i) a = packets S a :=
  add_sum_erase S (fun v => pile v a) hi

theorem FuelOffer.none (G : SimpleGraph V) (t z : V) (c : ℕ) :
    FuelOffer G t z c 0 0 := by
  intro i hi
  have : i = 0 := by omega
  subst i
  exact .of_le (by intro v; simp [pile])

theorem offer_pool {a c : ℕ} (S : Finset V)
    (one : ∀ i ∈ S, FuelOffer G t z c (pile i a) 1) :
    FuelOffer G t z c (packets S a) S.card := by
  induction S using Finset.induction_on with
  | empty => simpa [packets] using FuelOffer.none G t z c
  | @insert i S hi ih =>
    have step := ih (fun j hj => one j (mem_insert_of_mem hj))
    simpa [packets,hi,add_comm 1] using (one i (mem_insert_self ..)).join step

def shared (G : SimpleGraph V) (X : Finset V) (b c : V) :=
  ∃ a ∈ X, G.Adj b a ∧ G.Adj c a

theorem pair_mixed (X D S : Finset V)
    (near : ∀ a ∈ X, G.Adj a t) (far : ∀ b ∈ S, G.Adj z b) :
    ∃ (R T : Finset V) (m : ℕ) (W : Config V), R ⊆ D ∧ T ⊆ S ∧
      R.card+m = D.card ∧ T.card+m = S.card ∧
      W + packets R 2 + packets T 1 = packets D 2 + packets S 1 ∧
      FuelOffer G t z 2 W m ∧
      ∀ b ∈ T, ∀ c ∈ R, ¬shared G X b c := by
  by_cases hit : ∃ b ∈ S, ∃ c ∈ D, shared G X b c
  · obtain ⟨b,hb,c,hc,a,ha,ba,ca⟩ := hit
    obtain ⟨R,T,m,W,rd,ts,rc,tc,eq,offer,free⟩ :=
      pair_mixed X (D.erase c) (S.erase b) near
        (fun v hv => far v (mem_of_mem_erase hv))
    rw [card_erase_of_mem hc] at rc
    rw [card_erase_of_mem hb] at tc
    have := card_pos.mpr ⟨c,hc⟩
    have := card_pos.mpr ⟨b,hb⟩
    refine ⟨R,T,1+m,_,rd.trans (erase_subset ..),ts.trans (erase_subset ..),
      by omega,by omega,?_,(fuel_mixed (far b hb) ba ca (near a ha)).join offer,free⟩
    rw [add_assoc,add_assoc,← add_assoc W,eq,← packets_drop hc,← packets_drop hb]
    ac_rfl
  push Not at hit
  exact ⟨D,S,0,0,Subset.rfl,Subset.rfl,by simp,by simp,by simp,FuelOffer.none G t z 2,hit⟩
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hb

theorem pair_singles (X S : Finset V)
    (near : ∀ a ∈ X, G.Adj a t) (far : ∀ b ∈ S, G.Adj z b) :
    ∃ (T : Finset V) (l : ℕ) (W : Config V), T ⊆ S ∧
      T.card+2*l = S.card ∧ W + packets T 1 = packets S 1 ∧
      FuelOffer G t z 4 W l ∧
      ∀ b ∈ T, ∀ c ∈ T, shared G X b c → b = c := by
  by_cases hit : ∃ b ∈ S, ∃ c ∈ S, shared G X b c ∧ b ≠ c
  · obtain ⟨b,hb,c,hc,⟨a,ha,ba,ca⟩,bc⟩ := hit
    have hc' : c ∈ S.erase b := mem_erase.mpr ⟨bc.symm,hc⟩
    have sub := (erase_subset c (S.erase b)).trans (erase_subset b S)
    obtain ⟨T,l,W,ts,tc,eq,offer,free⟩ :=
      pair_singles X _ near (fun v hv => far v (sub hv))
    rw [card_erase_of_mem hc',card_erase_of_mem hb] at tc
    have := card_erase_lt_of_mem hc'
    rw [card_erase_of_mem hb] at this
    refine ⟨T,1+l,_,ts.trans sub,by omega,?_,
      (fuel_twins (far b hb) ba (far c hc) ca (near a ha)).join offer,free⟩
    rw [add_assoc,eq,add_assoc,packets_drop hc',packets_drop hb]
  push Not at hit
  exact ⟨S,0,0,Subset.rfl,by simp,by simp,FuelOffer.none G t z 4,hit⟩
termination_by S.card
decreasing_by exact lt_trans (card_erase_lt_of_mem hc') (card_erase_lt_of_mem hb)

end Pebbling
#print axioms Pebbling.pair_mixed
#print axioms Pebbling.pair_singles
