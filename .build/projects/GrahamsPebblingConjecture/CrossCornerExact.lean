import CrossSpread
import CrossCenteredFuel
import CrossSharperBudget
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} [DecidableRel H.Adj]
    {t z : I} {r : V} {C : Config (V × I)}

theorem CrossFamily.cornerExact {A B : Finset I} (h : CrossFamily G)
    (large : 22 ≤ Fintype.card V) {u : V}
    (left : CrossLayers G r u) (leftWide : 3 ≤ left.A.card)
    (right : CrossLayers H t z) (f : LongInterface H t z A B right.A)
    (miss : (right.A \ A).card ≤ 2)
    (back : ∀ a ∈ right.A, (B.filter (fun b => H.Adj b a)).card ≤ 2)
    (wide : 10 ≤ B.card+1)
    (mass : Fintype.card I*Fintype.card V ≤ ∑ y,C y) :
    Solvable (G □ H) C (r,t) := by
  by_contra bad
  let n := Fintype.card V
  let L := layerCost C
  obtain ⟨e,k,eq,pos,two,go,cap,center⟩ := f.first.centeredFuel h (by omega) left mass bad
  obtain ⟨c,fail,cz,credit⟩ := cycle_credit_full h (by omega) bad go
  have near (a) (ha : a ∈ A) := f.near a (f.sub ha)
  have az (a) (ha : a ∈ A) : a ≠ z := fun e => f.out (mem_union.mpr (.inl (e ▸ ha)))
  have small (a) (ha : a ∈ A) : L a ≤ n := by
    have lim := cross_pool_limit ∅ (by simp)
      (show Solvable H (pile a (1+1)) t from Produces.move (near a ha)) fail
    simp at lim
    exact le_of_not_gt fun gt => by have := (credit a (az a ha)).2 gt; omega
  have pick (b : I) : ∃ a, b ∈ B → a ∈ A ∧ H.Adj b a := by
    by_cases hb : b ∈ B
    · obtain ⟨a,ha,edge⟩ := f.link b hb
      exact ⟨a,fun _ => ⟨ha,edge⟩⟩
    exact ⟨t,fun m => (hb m).elim⟩
  choose g ok using pick
  have lim (b) (hb : b ∈ B) : c b+k/2 ≤ 3 := by
    rw [← cz]
    exact (cycle_limits (f.far b hb) (ok b hb).2 (near _ (ok b hb).1)
      (az _ (ok b hb).1).symm fail).1
  have bound : k ≤ 7 := by
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have := lim b hb
    omega
  have minimum : Fintype.card V+2*e ≤ ∑ x,C (x,z) := by
    have each := sum_le_sum (s := univ) (fun x _ => show 2*((C (x,z)+1)/2) ≤ C (x,z)+1 by omega)
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at each
    change 2*layerCost C z ≤ _ at each
    omega
  have cost_le (i : I) : L i ≤ ∑ x,C (x,i) :=
    sum_le_sum fun x _ => by omega
  have one (i : I) (iz : i ≠ z) (ex : n ≤ L i) : 1 ≤ c i :=
    (credit i iz).1 (ex.trans (cost_le i))
  by_cases high : 6 ≤ k
  · have spare (b) (hb : b ∈ B) : L b < n := by
      have := lim b hb
      by_contra! ex
      have := one b (f.far b hb).ne.symm ex
      omega
    have thin (b) (hb : b ∈ B) (a) (ha : a ∈ A) (ba : H.Adj b a) :
        (∑ x,C (x,a)) < n := by
      have nocr := (cycle_limits (f.far b hb) ba (near a ha) (az a ha).symm fail).2 (by omega)
      by_contra! ex
      have := (credit a (az a ha)).1 ex
      omega
    have remainder := f.second.loss h (by omega) mass bad
    rw [sum_insert f.out,card_insert_of_notMem f.out,sum_union f.dis,card_union_of_disjoint f.dis,
      Nat.add_mul,Nat.add_mul,one_mul,eq] at remainder
    have Bsum := sum_le_sum (s := B) fun i hi => show L i+1 ≤ n by have := spare i hi; omega
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at Bsum
    by_cases modest : e ≤ 2*B.card-1
    · let Y := A.filter fun a => L a < n
      have count := f.expand B (Subset.rfl) Y (filter_subset ..) (fun b hb a ha edge =>
        mem_filter.mpr ⟨ha,(cost_le a).trans_lt (thin b hb a ha edge)⟩)
      have Asum := sum_le_sum (s := A) fun i hi =>
        show L i+(if L i < n then 1 else 0) ≤ n by
          have := small i hi
          split <;> omega
      simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at Asum
      change (∑ i ∈ A,L i) + Y.card ≤ A.card*n at Asum
      simp only [n,L] at Asum Bsum
      omega
    have great : 48 ≤ C (u,z) := by
      rcases center with low|rich <;> omega
    let Y := A.filter fun a => L a+2 ≤ n
    have count := f.expand B (Subset.rfl) Y (filter_subset ..) (fun b hb a ha edge => by
      have nearEmpty : ∀ x ∈ left.A, C (x,a) = 0 :=
        fun x hx => corner_block left right great bad hx (f.sub ha)
      have drop := corner_ceiling (fiberAt C a) left.A nearEmpty
      change 2*L a+left.A.card ≤ (∑ x,C (x,a))+n at drop
      have := thin b hb a ha edge
      exact mem_filter.mpr ⟨ha,by omega⟩)
    have Asum := sum_le_sum (s := A) fun i hi =>
      show L i+(if L i+2 ≤ n then 2 else 0) ≤ n by
        have := small i hi
        split <;> omega
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at Asum
    change (∑ i ∈ A,L i) + Y.card*2 ≤ A.card*n at Asum
    simp only [n,L] at Asum Bsum
    omega
  let E := B.filter fun i => n < L i
  let X := B.filter fun i => n ≤ L i
  let Y := A.filter fun i => L i < n
  let U := B.filter fun i => L i < n
  have forced (b) (mb : b ∈ B) (fuel : 2 ≤ c b+k/2)
      (a) (ha : a ∈ A) (edge : H.Adj b a) : a ∈ Y := by
    have ca := (cycle_limits (f.far b mb) edge (near a ha) (az a ha).symm fail).2 (by omega)
    exact mem_filter.mpr ⟨ha,lt_of_not_ge fun le => by
      have := one a (az a ha) le; omega⟩
  have four (big : 4 ≤ k) : E.card = 0 ∧ B.card+1 ≤ Y.card+2 ∧ 2*X.card ≤ B.card+1 := by
    refine ⟨?_,?_,?_⟩
    · by_contra! ne
      obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      obtain ⟨mb,act⟩ := mem_filter.mp hb
      have := (credit b (f.far b mb).ne.symm).2 act
      have := lim b mb
      omega
    · have := f.expand B (Subset.rfl) Y (filter_subset ..) (fun b mb => forced b mb (by omega))
      omega
    · apply le_trans _ f.size
      apply cross_pack right.A X (fun b hb => f.two b (mem_filter.mp hb).1)
      intro b hb d hd a ha ba da
      obtain ⟨mb,ab⟩ := mem_filter.mp hb
      obtain ⟨md,ad⟩ := mem_filter.mp hd
      exact cycle_active_apart (f.far b mb) (f.far d md) ba da (f.near a ha) fail
        (by omega) (one b (f.far b mb).ne.symm ab) (one d (f.far d md).ne.symm ad)
  have apart (b) (hb : b ∈ E) (d) (hd : d ∈ E) (a) (ha : a ∈ right.A)
      (ba : H.Adj b a) (da : H.Adj d a) : b = d := by
    by_contra ne
    exact bad (common_gateway ne ba da (f.near a ha) C
      (h.oddEight (by omega) r _ (mem_filter.mp hb).2) (h.oddEight (by omega) r _ (mem_filter.mp hd).2))
  have spread : X.card+E.card ≤ Y.card+2 := by
    let R := Y ∪ (right.A \ A)
    have sub : R ⊆ right.A := union_subset ((filter_subset ..).trans f.sub) sdiff_subset
    have es : E ⊆ X := by
      intro i hi
      obtain ⟨m,big⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨m,le_of_lt big⟩
    have both (b) (hb : b ∈ X) : 2 ≤ (R.filter (H.Adj b)).card := by
      obtain ⟨mb,act⟩ := mem_filter.mp hb
      have cb := one b (f.far b mb).ne.symm act
      apply (f.two b mb).trans
      apply card_le_card
      intro a ha
      obtain ⟨wa,edge⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_union.mpr ?_,edge⟩
      by_cases ha : a ∈ A
      · exact .inl (forced b mb (by omega) a ha edge)
      exact .inr (mem_sdiff.mpr ⟨wa,ha⟩)
    have reverse (a) (ha : a ∈ R) : (X.filter (fun i => H.Adj i a)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (show X ⊆ B from filter_subset ..))).trans (back a (sub ha))
    have unique (b) (hb : b ∈ E) (d) (hd : d ∈ X) (a) (ha : a ∈ R)
        (ba : H.Adj b a) (da : H.Adj d a) : b = d := by
      obtain ⟨mb,big⟩ := mem_filter.mp hb
      obtain ⟨md,act⟩ := mem_filter.mp hd
      exact cycle_spacing (f.far d md) ba da (f.near _ (sub ha)) (f.far b mb).ne fail
        (by omega) ((credit b (f.far b mb).ne.symm).2 big) (one d (f.far d md).ne.symm act)
    exact (cycle_spread R X E es both reverse unique).trans
      ((card_union_le ..).trans (Nat.add_le_add_left miss _))
  have price (b) (hb : b ∈ B) : L b + L (g b) ≤ 2*n :=
    gateway_charge (h.oddBoundEight (by omega) r).one (h.oddBoundEight (by omega) r).two C bad
      (ok b hb).2 (near _ (ok b hb).1)
  have inj : Set.InjOn g E := by
    intro b hb d hd eq
    have q := ok b (mem_filter.mp hb).1
    exact apart b hb d hd (g b) (f.sub q.1) q.2 (eq.symm ▸ (ok d (mem_filter.mp hd).1).2)
  have saves := cycle_savings n A B L g small (fun b hb => (ok b hb).1) price inj
  have split : U.card+X.card+1 = B.card+1 := by
    have := card_filter_add_card_filter_not (s := B) (fun i => L i < n)
    simpa [U,X] using this
  have enough : e+E.card ≤ U.card+Y.card := by
    by_cases mid : 4 ≤ k
    · obtain ⟨_,_,_⟩ := four mid
      omega
    omega
  have loss := f.second.loss h (by omega) mass bad
  rw [sum_insert f.out,card_insert_of_notMem f.out,sum_union f.dis,card_union_of_disjoint f.dis,
      Nat.add_mul,Nat.add_mul,one_mul,eq] at loss
  simp only [U,Y,E,n,L] at saves enough

  omega
end Pebbling
#print axioms Pebbling.CrossFamily.cornerExact
