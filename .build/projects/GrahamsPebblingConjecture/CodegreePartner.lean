import GatewayCharge

namespace Pebbling
open Finset SimpleGraph
universe u v
variable {V : Type v} {I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {r : V} {p : ℕ}

def TwoWays (H : SimpleGraph I) (t : I) : Prop :=
  ∀ i, i ≠ t → ¬ H.Adj i t →
    ∃ a b, a ≠ b ∧ H.Adj t a ∧ H.Adj t b ∧ H.Adj a i ∧ H.Adj b i

theorem two_ways_product {H : SimpleGraph I} {t : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ways : TwoWays H t)
    (C : Config (V × I)) (size : Fintype.card I * p ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  classical
  by_contra bad
  let fails (n : ℕ) := ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (s : J) (D : Config (V × J)) (K : SimpleGraph J), TwoWays K s ∧ Fintype.card J = n ∧
      Fintype.card J * p ≤ (∑ z, D z) ∧ ¬ Solvable (G □ K) D (r,s)
  have existsFailure : ∃ n, fails n :=
    ⟨_, I, inferInstance, inferInstance, t, C, H, ways, rfl, size, bad⟩
  obtain ⟨J, fintype, decEq, s, D, K, dbl, order, mass, fail⟩ := Nat.find_spec existsFailure
  let F := univ.filter (fun i => i ≠ s ∧ ¬ K.Adj i s)
  have mem (i : J) : i ∈ F ↔ i ≠ s ∧ ¬ K.Adj i s := by simp [F]
  have expensive (j : J) (hj : j ∈ F) : p < layerCost D j := by
    obtain ⟨ne,far⟩ := (mem j).mp hj
    obtain ⟨a,_,_,sa,_,aj,_⟩ := dbl j ne far
    by_contra! cheap
    let S := univ.erase j
    let T : S := ⟨s,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩
    have keep (i) (e : K.Adj s i) : i ∈ S :=
      mem_erase.mpr ⟨fun h => far (h ▸ e.symm),mem_univ _⟩
    let g : J → S := fun _ => ⟨a,keep a sa⟩
    have reach (i : J) (hi : i ∉ S) : K.Adj i (g i).val := by
      have eq : i=j := by simpa [S] using hi
      subst i
      exact aj.symm
    have smaller : Fintype.card S < Nat.find existsFailure := by
      have h : S.card+1 = Fintype.card J := by
        simpa [S] using card_erase_add_one (mem_univ j)
      rw [Fintype.card_coe]
      omega
    have good : TwoWays (K.induce (S : Set J)) T := by
      intro i hi no
      obtain ⟨x,y,xy,sx,sy,xi,yi⟩ := dbl i.val (fun h => hi (Subtype.ext h)) no
      exact ⟨⟨x,keep x sx⟩,⟨y,keep y sy⟩,fun h => xy (congrArg Subtype.val h),sx,sy,xi,yi⟩
    have core (B : Config (V × S)) (big : S.card*p ≤ ∑ x, B x) :
        Solvable (G □ K.induce (S : Set J)) B (r,T) := by
      by_contra no
      exact (not_le_of_gt smaller) (Nat.find_min' existsFailure
        ⟨S,inferInstance,inferInstance,T,B,_,good,rfl,by simpa using big,no⟩)
    have card : S.card+1 = Fintype.card J := by
      simpa [S] using card_erase_add_one (mem_univ j)
    rw [← card,Nat.succ_mul] at mass
    have high := omitted_layer_cost_of_unsolved G K S g r T D _ _ mass reach core fail
    have eq : Sᶜ = {j} := by ext; simp [S]
    rw [eq,sum_singleton] at high
    omega
  have pick (i : J) : ∃ a b : J, i ∈ F →
      a ≠ b ∧ K.Adj s a ∧ K.Adj s b ∧ K.Adj a i ∧ K.Adj b i := by
    by_cases hi : i ∈ F
    · obtain ⟨a,b,h⟩ := dbl i ((mem i).mp hi).1 ((mem i).mp hi).2
      exact ⟨a,b,fun _ => h⟩
    exact ⟨s,s,fun h => (hi h).elim⟩
  choose a b ok using pick
  have dis (i k : J) (hi : i ∈ F) (hk : k ∈ F) (x : J)
      (ix : K.Adj i x) (kx : K.Adj k x) (xs : K.Adj x s) : i=k := by
    by_contra ne
    exact fail (common_gateway ne ix kx xs D (two _ (expensive i hi)) (two _ (expensive k hk)))
  have outside (i) (hi : i ∈ F) : b i ∉ F :=
    fun h => ((mem _).mp h).2 (ok i hi).2.2.1.symm
  have unique (i) (hi : i ∈ F) (k) (hk : k ∈ F)
      (_ : p < layerCost D i) (_ : p < layerCost D k) (h : b i = b k) : i=k :=
    dis i k hi hk (b i) (ok i hi).2.2.2.2.symm
      (h.symm ▸ (ok k hk).2.2.2.2.symm) (ok i hi).2.2.1.symm
  have price (i) (hi : i ∈ F) : layerCost D i + layerCost D (b i) ≤ 2*p :=
    gateway_charge base two D fail (ok i hi).2.2.2.2.symm (ok i hi).2.2.1.symm
  let S := (F ∪ F.image b)ᶜ
  have bound := charged_sum F (layerCost D) b outside unique price
  have eq : F.filter (fun i => p < layerCost D i) = F := filter_true_of_mem expensive
  have cheap : (∑ i ∈ Sᶜ, layerCost D i) ≤ Sᶜ.card*p := by
    simpa only [S,compl_compl,eq] using bound
  have hs : s ∈ S := by
    unfold S
    rw [mem_compl,mem_union]
    rintro (h|h)
    · exact ((mem s).mp h).1 rfl
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact (ok i hi).2.2.1.ne e.symm
  let T : S := ⟨s,hs⟩
  have keep (i) (hi : i ∈ F) : a i ∈ S := by
    apply mem_compl.mpr
    rw [mem_union]
    rintro (h|h)
    · exact ((mem _).mp h).2 (ok i hi).2.1.symm
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    have same := dis i k hi hk (a i) (ok i hi).2.2.2.1.symm
      (e ▸ (ok k hk).2.2.2.2.symm) (ok i hi).2.1.symm
    subst k
    exact (ok i hi).1 e.symm
  have route (i : J) : ∃ x : S, i ∉ S → K.Adj i x.val := by
    by_cases hi : i ∈ F
    · exact ⟨⟨a i,keep i hi⟩,fun _ => (ok i hi).2.2.2.1.symm⟩
    refine ⟨T,fun h => ?_⟩
    by_contra no
    exact hi ((mem i).mpr ⟨fun e => h (e.symm ▸ hs),no⟩)
  choose g reach using route
  have center (i : S) (ne : i ≠ T) : (K.induce (S : Set J)).Adj i T := by
    by_contra no
    exact mem_compl.mp i.property (mem_union_left _ ((mem i.val).mpr ⟨fun e => ne (Subtype.ext e),no⟩))
  have total : S.card*p + Sᶜ.card*p ≤ ∑ x, D x := by
    rw [← Nat.add_mul,add_comm S.card,card_compl_add_card]
    exact mass
  exact (not_le_of_gt (omitted_layer_cost_of_unsolved G K S g r T D _ _ total reach
    (fun B big => centered_product_sufficient G _ r T p center base two B (by simpa using big)) fail)) cheap

end Pebbling
#print axioms Pebbling.two_ways_product
