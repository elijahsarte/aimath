import LinearDemands

/- OpenAI Codex. Remainder obstructions for mixed-layer supplies. -/
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} {H : SimpleGraph I} {p q : ℕ}

omit [DecidableEq V] in
private theorem split_mass (C : Config V) (a : ℕ) (h : a ≤ ∑ v, C v) :
    ∃ A B : Config V, A + B = C ∧ ∑ v, A v = a := by
  classical
  induction a with
  | zero => exact ⟨0,C,by simp⟩
  | succ a ih =>
    obtain ⟨A,B,e,ha⟩ := ih (by omega)
    obtain ⟨x,hx⟩ : ∃ x, 0 < B x := by
      by_contra! hn
      have bz : B = 0 := funext fun x => Nat.eq_zero_of_le_zero (hn x)
      rw [bz,add_zero] at e
      subst C
      omega
    refine ⟨A + pile x 1, Function.update B x (B x - 1), ?_, ?_⟩
    · rw [← e]
      funext y
      by_cases hy : y = x
      · subst y
        simp [pile]
        omega
      · simp [pile,hy]
    · simp [sum_add_distrib, pile,ha]

theorem Sufficient.packets (hg : Sufficient G p) (r : V)
    (d : ℕ) (C : Config V) (h : p*d ≤ ∑ v, C v) : Produces G C (pile r d) := by
  induction d generalizing C with
  | zero => exact Produces.of_le (fun x => by simp [pile])
  | succ d ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨A,B,e,ha⟩ := split_mass C p (by omega)
    subst C
    have hb : p*d ≤ ∑ v, B v := by
      simp only [Pi.add_apply, sum_add_distrib, ha] at h
      omega
    have eq : pile r 1 + pile r d = pile r (d+1) := by
      funext x
      by_cases hx : x = r <;> simp [pile,hx,Nat.add_comm]
    rw [← eq]
    exact (hg A ha.ge r).add (ih B hb)

def adjustedMass (C : Config (V × I)) (r : V) (p : ℕ) (i : I) :=
  (∑ x, C (x,i)) + (p-1)*C (r,i)

theorem unsolved_remainder (hg : Sufficient G p) (hh : Sufficient H q)
    (hp : 1 ≤ p) (C : Config (V × I)) (r : V) (t : I)
    (mass : p*q ≤ ∑ i, ∑ x, C (x,i)) (bad : ¬Solvable (G □ H) C (r,t)) :
    p + (p-1)*(∑ i, C (r,i)) ≤ ∑ i, adjustedMass C r p i % p := by
  let stock : Config I := fun i => adjustedMass C r p i / p
  have small : (∑ i, stock i) < q := by
    by_contra! enough
    apply bad
    apply independent_fiber_delivery C stock _ (hh stock enough t)
    intro i
    apply linear_root_credit (cost := p) (offset := 0) _ hp
    · intro d D hd
      exact hg.packets r d D (by simpa using hd)
    · rw [Nat.add_zero]
      exact Nat.mul_div_le _ _
  have bound := Nat.mul_le_mul_left p (Nat.succ_le_of_lt small)
  rw [Nat.mul_succ] at bound
  have eq : (∑ i, adjustedMass C r p i % p) + p*(∑ i, stock i) =
      (∑ i, ∑ x, C (x,i)) + (p-1)*(∑ i, C (r,i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.mod_add_div _ _
  omega

#print axioms unsolved_remainder

/-- Even the layers that leave a nonzero remainder must outnumber the
pebbles in the target column by at least two. -/
theorem unsolved_active_layers (hg : Sufficient G p) (hh : Sufficient H q)
    (hp : 1 ≤ p) (C : Config (V × I)) (r : V) (t : I)
    (mass : p*q ≤ ∑ i, ∑ x, C (x,i)) (bad : ¬Solvable (G □ H) C (r,t)) :
    (∑ i, C (r,i)) + 2 ≤ (univ.filter (fun i => adjustedMass C r p i % p ≠ 0)).card := by
  let s := univ.filter (fun i => adjustedMass C r p i % p ≠ 0)
  have h := unsolved_remainder hg hh hp C r t mass bad
  have hu : (∑ i, adjustedMass C r p i % p) ≤ (p-1)*s.card := by
    calc
      _ = ∑ i ∈ s, adjustedMass C r p i % p := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi hn
        simpa [s,hi] using hn
      _ ≤ ∑ _i ∈ s, (p-1) := by
        apply sum_le_sum
        intro i _
        have := Nat.mod_lt (adjustedMass C r p i) hp
        omega
      _ = _ := by simp [Nat.mul_comm]
  change (∑ i, C (r,i)) + 2 ≤ s.card
  by_contra! hn
  have hb := Nat.mul_le_mul_left (p-1)
    (show s.card ≤ (∑ i, C (r,i)) + 1 by omega)
  rw [Nat.mul_succ] at hb
  omega

#print axioms unsolved_active_layers

/-- Any legal partial deliveries to the target column must leave enough
waste in the remaining layers to offset the packets already delivered. -/
theorem unsolved_partial_budget (hg : Sufficient G p) (hh : Sufficient H q)
    (C : Config (V × I)) (r : V) (t : I) (B : I → Config V) (k : Config I)
    (plan : Produces (G □ H) C (fun z => B z.2 z.1 + pile r (k z.2) z.1))
    (bad : ¬Solvable (G □ H) C (r,t)) :
    p + p * (∑ i, k i) + (∑ i, ∑ x, B i x) ≤
      p*q + ∑ i, (∑ x, B i x) % p := by
  let m := fun i => ∑ x, B i x
  let stock : Config I := fun i => m i / p + k i
  have small : (∑ i, stock i) < q := by
    by_contra! enough
    apply bad
    apply plan.trans
    apply independent_fiber_delivery _ stock _ (hh stock enough t)
    intro i
    have hb := hg.packets r (m i / p) (B i) (Nat.mul_div_le _ _)
    have eq : pile r (stock i) = pile r (m i / p) + pile r (k i) := by
      funext x
      by_cases hx : x = r <;> simp [pile,stock,hx]
    rw [eq]
    exact hb.add (Produces.of_le le_rfl)
  have bound := Nat.mul_le_mul_left p (Nat.succ_le_of_lt small)
  simp only [stock, sum_add_distrib, Nat.mul_succ, Nat.mul_add] at bound
  have eq : (∑ i, m i % p) + p * (∑ i, m i / p) = ∑ i, m i := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.mod_add_div _ _
  change p + p * (∑ i, k i) + (∑ i, m i) ≤ p*q + ∑ i, m i % p
  omega

#print axioms unsolved_partial_budget

omit [Fintype V] in
private theorem walk_batch {x r : V} (w : G.Walk x r) (n : ℕ) :
    Produces G (pile x (2^w.length*n)) (pile r n) := by
  induction w with
  | @nil u => simpa using (Produces.of_le (G := G) (le_refl (pile u n)))
  | cons e w ih =>
    rw [Walk.length_cons, pow_succ', Nat.mul_assoc]
    exact (Produces.pairs e _).trans ih

/-- Reserve disjoint stacks along arbitrary walks. The savings on all these
packets must fit in the total layer remainder allowance. -/
theorem unsolved_walk_savings (hg : Sufficient G p) (hh : Sufficient H q)
    (C : Config (V × I)) (r : V) (t : I) (w : ∀ x, G.Walk x r)
    (k : I → V → ℕ) (fit : ∀ i x, 2^(w x).length * k i x ≤ C (x,i))
    (mass : p*q ≤ ∑ i, ∑ x, C (x,i)) (bad : ¬Solvable (G □ H) C (r,t)) :
    p + p * (∑ i, ∑ x, k i x) ≤
      (∑ i, ∑ x, 2^(w x).length * k i x) + Fintype.card I * (p-1) := by
  let a := fun i x => 2^(w x).length * k i x
  let B := fun i x => C (x,i) - a i x
  let K := fun i => ∑ x, k i x
  have plan : Produces (G □ H) C (fun z => B z.2 z.1 + pile r (K z.2) z.1) := by
    have h := Produces.sum univ
      (fun i => layer i (fun x => C (x,i)))
      (fun i => layer i (B i + pile r (K i))) (G := G □ H) (by
        intro i _
        apply Produces.layer
        have h1 := Produces.sum univ (fun x => pile x (a i x))
          (fun x => pile r (k i x)) (fun x _ => walk_batch (w x) (k i x))
        have he : B i + (∑ x, pile x (a i x)) = fun x => C (x,i) := by
          funext x
          simp [pile,B,a,Nat.sub_add_cancel (fit i x)]
        have hd : (∑ x, pile r (k i x)) = pile r (K i) := by
          funext x
          by_cases hx : x = r <;> simp [pile,K,hx]
        rw [hd] at h1
        rw [← he]
        exact (Produces.of_le le_rfl).add h1)
    have src : (∑ i, layer i (fun x => C (x,i))) = C := by
      funext z
      simp [layer]
    have dst : (∑ i, layer i (B i + pile r (K i))) =
        fun z : V × I => B z.2 z.1 + pile r (K z.2) z.1 := by
      funext z
      simp [layer]
    rwa [src,dst] at h
  have h := unsolved_partial_budget hg hh C r t B K plan bad
  have total : (∑ i, ∑ x, B i x) + (∑ i, ∑ x, a i x) = ∑ i, ∑ x, C (x,i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (fit i x)
  have waste : (∑ i, (∑ x, B i x) % p) ≤ Fintype.card I * (p-1) := by
    have hp : 0 < p := by
      by_contra! hn
      apply bad
      apply independent_fiber_delivery C (fun _ => q) _ (hh _ _ t)
      · intro i
        exact hg.packets r q _ (by simp [Nat.eq_zero_of_le_zero hn])
      · exact single_le_sum (f := fun _ => q) (fun _ _ => Nat.zero_le _) (mem_univ t)
    simpa using (sum_le_sum (s := univ) (f := fun i => (∑ x, B i x) % p)
      (g := fun _ => p-1) (fun i _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ hp)))
  change p + p * (∑ i, K i) ≤ (∑ i, ∑ x, a i x) + Fintype.card I * (p-1)
  omega

#print axioms unsolved_walk_savings

theorem unsolved_half_cost (hg : Sufficient G p) (hh : Sufficient H q)
    (hp : 0 < p) (C : Config (V × I)) (r : V) (t : I) (w : ∀ x, G.Walk x r)
    (k : I → V → ℕ) (fit : ∀ i x, 2^(w x).length * k i x ≤ C (x,i))
    (cheap : ∀ i x, 0 < k i x → 2 * 2^(w x).length ≤ p)
    (mass : p*q ≤ ∑ i, ∑ x, C (x,i)) (bad : ¬Solvable (G □ H) C (r,t)) :
    (∑ i, ∑ x, k i x) + 2 < 2 * Fintype.card I := by
  have h := unsolved_walk_savings hg hh C r t w k fit mass bad
  have hcost : 2 * (∑ i, ∑ x, 2^(w x).length * k i x) ≤
      p * (∑ i, ∑ x, k i x) := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
    by_cases hx : k i x = 0
    · simp [hx]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (cheap i x (Nat.pos_of_ne_zero hx))
  have hc : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨t⟩
  have hs := Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hc
  rw [Nat.mul_comm (Fintype.card I) p] at hs
  by_contra! hn
  have hb := Nat.mul_le_mul_left p hn
  rw [Nat.mul_add, ← Nat.mul_assoc p 2, Nat.mul_comm p 2, Nat.mul_assoc] at hb
  omega

#print axioms unsolved_half_cost

/-- Compress toward any layer. Even a partial delivery retaining a sufficient
residual supply there would solve the original clique product. -/
theorem unsolved_compressed_residual (hg : Sufficient G p)
    (C : Config (V × I)) (r : V) (t i : I)
    (bad : ¬Solvable (withClique G I) C (r,t))
    (R : Config V) (h : Produces G (compressed C i) (pile r 1 + R)) :
    (∑ x, R x) < p := by
  by_contra! enough
  have two : Produces G (compressed C i) (pile r 2) := by
    have eq : pile r 1 + pile r 1 = pile r 2 := by
      funext x
      by_cases hx : x = r <;> simp [pile,hx]
    rw [← eq]
    exact h.trans ((Produces.of_le le_rfl).add (hg R enough r))
  apply bad
  apply (compress_legal G C i).trans
  have h2 := two.layer (⊤ : SimpleGraph I) i
  rw [layer_pile] at h2
  apply h2.trans
  by_cases hi : i = t
  · subst i
    apply Produces.of_le
    intro z
    by_cases hz : z = (r,t) <;> simp [pile,hz]
  exact Produces.move (boxProd_adj_right.mpr ((top_adj i t).mpr hi))

theorem unsolved_compressed_cost (hg : Sufficient G p)
    (C : Config (V × I)) (r : V) (t i : I)
    (bad : ¬Solvable (withClique G I) C (r,t))
    (A : Config V) (ha : A ≤ compressed C i) (sol : Solvable G A r) :
    (∑ x, compressed C i x) < p + ∑ x, A x := by
  let R := fun x => compressed C i x - A x
  have eq : A + R = compressed C i := by
    funext x
    exact Nat.add_sub_of_le (ha x)
  have h := unsolved_compressed_residual hg C r t i bad R (by
    rw [← eq]
    exact sol.add (Produces.of_le le_rfl))
  rw [← eq]
  simp only [Pi.add_apply,sum_add_distrib]
  omega

#print axioms unsolved_compressed_residual
#print axioms unsolved_compressed_cost

/-- The price of any successful subconfiguration after backward compression
must exceed p minus the rounded-up half mass on the target side. -/
theorem prism_backward_price (hg : Sufficient G p)
    (C : Config (V × Bool)) (r : V)
    (mass : 2*p ≤ ∑ x, (C (x,false) + C (x,true)))
    (bad : ¬Solvable (withClique G Bool) C (r,false))
    (A : Config V) (ha : A ≤ compressed C true) (sol : Solvable G A r) :
    p < (∑ x, A x) + ∑ x, (C (x,false)+1)/2 := by
  have h := unsolved_compressed_cost hg C r false true bad A ha sol
  have eq : (∑ x, (C (x,false) + C (x,true))) =
      (∑ x, compressed C true x) + ∑ x, (C (x,false)+1)/2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp [compressed,sent]
    omega
  omega

#print axioms prism_backward_price

/-- A price bound for rich configurations suffices. Only the number
of odd piles matters, so support bounds also apply. -/
theorem prism_of_odd_price (hg : Sufficient G p)
    (C : Config (V × Bool)) (r : V)
    (mass : 2*p ≤ ∑ x, (C (x,false) + C (x,true)))
    (cheap : ∀ B : Config V, p < ∑ x, B x →
      ∃ A : Config V, A ≤ B ∧ Solvable G A r ∧
        (∑ x, A x) + (∑ x, B x % 2) ≤ p+2) :
    Solvable (withClique G Bool) C (r,false) := by
  by_contra bad
  let T : Config V := fun x => C (x,false)
  let B : Config V := fun x => C (x,true)
  have small : (∑ x, compressed C false x) < p := by
    by_contra! enough
    have h := (hg _ enough r).layer (⊤ : SimpleGraph Bool) false
    rw [layer_pile] at h
    exact bad ((compress_legal G C false).trans h)
  have eq : 2*(∑ x, compressed C false x) + (∑ x, B x % 2) =
      (∑ x, (C (x,false)+C (x,true))) + ∑ x, T x := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp [compressed,sent,T,B]
    omega
  have tsmall : (∑ x, T x) < p := by
    apply lt_of_le_of_lt _ small
    apply sum_le_sum
    intro x _
    simp [compressed,sent,T]
  have large : p < ∑ x, B x := by
    rw [sum_add_distrib] at mass
    change 2*p ≤ (∑ x, T x) + ∑ x, B x at mass
    omega
  obtain ⟨A,ha,sol,hc⟩ := cheap B large
  have hfit : A ≤ compressed C true := by
    intro x
    apply le_trans (ha x)
    simp [compressed,sent,B]
  have low := prism_backward_price hg C r mass bad A hfit sol
  have rnd : (∑ x, (C (x,false)+1)/2) ≤ ∑ x, T x := by
    refine sum_le_sum fun x _ => ?_
    dsimp [T]
    omega
  omega

#print axioms prism_of_odd_price

/-- Only finitely many all-odd nonzero piles need inspection. -/
theorem prism_minimal_test (hg : Sufficient G p)
    (C : Config (V × Bool)) (r : V)
    (mass : 2*p ≤ ∑ x, (C (x,false) + C (x,true)))
    (test : ∀ a : Config V, (∑ x, a x) = p+1 →
      ∃ A : Config V, (∀ x, A x ≤ 2*a x-1) ∧ Solvable G A r ∧
        (∑ x, A x) + p ≤ ∑ x, (2*a x-1)) :
    Solvable (withClique G Bool) C (r,false) := by
  by_contra bad
  let B : Config V := fun x => C (x,true)
  let c := fun x => (B x + 1)/2
  have small : (∑ x, compressed C false x) < p := by
    by_contra! enough
    have h := (hg _ enough r).layer (⊤ : SimpleGraph Bool) false
    rw [layer_pile] at h
    exact bad ((compress_legal G C false).trans h)
  have eq : (∑ x, compressed C false x) + ∑ x, c x =
      ∑ x, (C (x,false)+C (x,true)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp [compressed,sent,c,B]
    omega
  obtain ⟨a,b,hab,ha⟩ := split_mass c (p+1) (by omega)
  obtain ⟨A,fit,sol,hcost⟩ := test a ha
  have le : ∀ x, 2*a x-1 ≤ B x := by
    intro x
    have h := congrFun hab x
    simp only [Pi.add_apply,c] at h
    omega
  have hfit : A ≤ compressed C true := by
    intro x
    apply le_trans ((fit x).trans (le x))
    simp [compressed,sent,B]
  have bound := unsolved_compressed_cost hg C r false true bad A hfit sol
  have bigger : (∑ x, (2*a x-1)) ≤ ∑ x, compressed C true x := by
    apply sum_le_sum
    intro x _
    apply le_trans (le x)
    simp [compressed,sent,B]
  omega

#print axioms prism_minimal_test

/-- At eccentricity at most two, every minimal test has a packet
of cost at most four, and an occupied gateway saves one. -/
theorem radius_two_test (r : V) (hn : Fintype.card V ≤ p)
    (near : ∀ x, x = r ∨ G.Adj x r ∨ ∃ y, G.Adj x y ∧ G.Adj y r)
    (a : Config V) (ha : (∑ x, a x) = p+1) :
    ∃ A : Config V, (∀ x, A x ≤ 2*a x-1) ∧ Solvable G A r ∧
      (∑ x, A x) + p ≤ ∑ x, (2*a x-1) := by
  classical
  let s := univ.filter fun x => 0 < a x
  let d := univ.filter fun x => 2 ≤ a x
  have es : s.card = ∑ x, if 0 < a x then 1 else 0 := by simp [s]
  have ed : d.card = ∑ x, if 2 ≤ a x then 1 else 0 := by simp [d]
  have total : (∑ x, (2*a x-1)) + s.card = 2*(p+1) := by
    rw [← ha, mul_sum]
    rw [es]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split <;> omega
  have order : s.card ≤ p := (card_le_univ _).trans hn
  by_contra bad
  have empty : a r = 0 := by
    by_contra! h
    apply bad
    refine ⟨pile r 1, ?_, Produces.of_le le_rfl, ?_⟩
    · intro x
      by_cases hx : x = r <;> simp [pile,hx]; omega
    · simp [pile]
      omega
  have hr : r ∉ s := by simp [s,empty]
  have room : s.card+1 ≤ p := by
    have := card_le_univ (insert r s)
    rw [card_insert_of_notMem hr] at this
    omega
  have gate : ∀ x, ∃ y, x ∈ d → G.Adj x y ∧ G.Adj y r ∧ y ∉ s := by
    intro x
    by_cases hx : x ∈ d
    · have h := (mem_filter.mp hx).2
      rcases near x with e|e|⟨y,e,g⟩
      · subst x
        omega
      · exfalso
        apply bad
        refine ⟨pile x 2, ?_, Produces.move e, ?_⟩
        · intro v
          by_cases hv : v = x <;> simp [pile,hv]; omega
        · simp [pile]
          omega
      · refine ⟨y, fun _ => ⟨e,g,?_⟩⟩
        intro hy
        have h' := (mem_filter.mp hy).2
        apply bad
        refine ⟨pile x 2 + pile y 1, ?_, ?_, ?_⟩
        · intro v
          by_cases hv : v = x
          · subst v
            simp [pile,e.ne]
            omega
          by_cases hw : v = y
          · subst v
            simp [pile,hv]
            omega
          simp [pile,hv,hw]
        · have he : pile y 1 + pile y 1 = pile y 2 := by
            funext v
            by_cases hv : v = y <;> simp [pile,hv]
          apply ((Produces.move e).add (Produces.of_le (le_refl (pile y 1)))).trans
          rw [he]
          exact Produces.move g
        · simp [pile,sum_add_distrib]
          omega
    exact ⟨r,fun h => (hx h).elim⟩
  choose f hf using gate
  have capacity (x : V) (hx : x ∈ d) : s.card + 2 ≤ p := by
    obtain ⟨_,g,hm⟩ := hf x hx
    have h := card_le_univ (insert (f x) (insert r s))
    rw [card_insert_of_notMem (by simp [g.ne,hm]),card_insert_of_notMem hr] at h
    omega
  have limited (x : V) : a x ≤ 2 := by
    by_contra! h
    have hx : x ∈ d := by simp [d]; omega
    obtain ⟨e,g,_⟩ := hf x hx
    have hc := capacity x hx
    apply bad
    refine ⟨pile x 4, ?_, (Produces.pairs e 2).trans (Produces.move g), ?_⟩
    · intro v
      by_cases hv : v = x <;> simp [pile,hv]; omega
    · simp [pile]
      omega
  have inj : Set.InjOn f ↑d := by
    intro x hx y hy same
    by_contra ne
    have h := (mem_filter.mp hx).2
    have h' := (mem_filter.mp hy).2
    obtain ⟨e,g,_⟩ := hf x hx
    have e' := (hf y hy).1
    rw [← same] at e'
    have hc := capacity x hx
    apply bad
    refine ⟨pile x 2 + pile y 2, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : v = x
      · subst v
        simp [pile,ne]
        omega
      by_cases hw : v = y
      · subst v
        simp [pile,hv]
        omega
      simp [pile,hv,hw]
    · apply ((Produces.move e).add (Produces.move e')).trans
      have he : pile (f x) 1 + pile (f x) 1 = pile (f x) 2 := by
        funext v
        by_cases hv : v = f x <;> simp [pile,hv]
      rw [he]
      exact Produces.move g
    · simp [pile,sum_add_distrib]
      omega
  have dis : Disjoint s (d.image f) := by
    apply Finset.disjoint_left.mpr
    intro y hy hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (hf x hx).2.2 hy
  have h := card_le_univ (s ∪ d.image f)
  rw [card_union_of_disjoint dis,card_image_iff.mpr inj] at h
  have count : s.card+d.card = ∑ x, a x := by
    rw [es,ed]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := limited x
    split <;> split <;> omega
  omega

#print axioms radius_two_test

theorem radius_two_prism (hg : Sufficient G p) (r : V)
    (near : ∀ x, x = r ∨ G.Adj x r ∨ ∃ y, G.Adj x y ∧ G.Adj y r)
    (C : Config (V × Bool)) (mass : 2*p ≤ ∑ x, (C (x,false) + C (x,true))) :
    Solvable (withClique G Bool) C (r,false) := by
  let : Nonempty V := ⟨r⟩
  exact prism_minimal_test hg C r mass (radius_two_test r (order_le_sufficient hg) near)

#print axioms radius_two_prism

theorem prism_two_test (hg : Sufficient G p)
    (C : Config (V × Bool)) (r : V)
    (mass : 2*p ≤ ∑ x, (C (x,false) + C (x,true)))
    (test : ∀ a : Config V, (∑ x, a x) = p+1 →
      Produces G (fun x => 2*a x-1) (pile r 2)) :
    Solvable (withClique G Bool) C (r,false) := by
  by_contra bad
  let B : Config V := fun x => C (x,true)
  let c := fun x => (B x + 1)/2
  have small : (∑ x, compressed C false x) < p := by
    by_contra! enough
    have h := (hg _ enough r).layer (⊤ : SimpleGraph Bool) false
    rw [layer_pile] at h
    exact bad ((compress_legal G C false).trans h)
  have eq : (∑ x, compressed C false x) + ∑ x, c x =
      ∑ x, (C (x,false)+C (x,true)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp [compressed,sent,c,B]
    omega
  obtain ⟨a,b,hab,ha⟩ := split_mass c (p+1) (by omega)
  have le : ∀ x, 2*a x-1 ≤ B x := by
    intro x
    have h := congrFun hab x
    simp only [Pi.add_apply,c] at h
    omega
  have fit : (fun x => 2*a x-1) ≤ compressed C true := by
    intro x
    apply le_trans (le x)
    simp [compressed,sent,B]
  have h := ((Produces.of_le fit).trans (test a ha)).layer (⊤ : SimpleGraph Bool) true
  rw [layer_pile] at h
  exact bad ((compress_legal G C true).trans (h.trans
    (Produces.move (boxProd_adj_right.mpr ((top_adj true false).mpr (by decide))))))

#print axioms prism_two_test

omit [Fintype V] in
private theorem detour_aux {x r : V} (w : G.Walk x r) :
    Produces G ((fun v => w.support.count v) + pile x 1) (pile r 2) := by
  induction w with
  | @nil y =>
    apply Produces.of_le
    intro v
    by_cases h : v = y <;> simp [pile,h,Ne.symm]
  | @cons a b c edge w ih =>
    have supply : (fun v => (Walk.cons edge w).support.count v) =
        (fun v => w.support.count v) + pile a 1 := by
      funext v
      by_cases h : a = v <;> simp [Walk.support_cons,pile,h,Ne.symm]
    have two : pile a 1 + pile a 1 = pile a 2 := by
      funext v
      by_cases h : v = a <;> simp [pile,h]
    rw [supply,add_assoc,two]
    exact ((Produces.of_le (le_refl (fun v => w.support.count v))).add
      (Produces.move edge)).trans ih

theorem occupied_detour {x y r : V} (w : G.Walk x y) (path : w.IsPath)
    (last : G.Adj y r) (D : Config V) (pair : 2 ≤ D x)
    (occ : ∀ v ∈ w.support, 1 ≤ D v) :
    ∃ A : Config V, A ≤ D ∧ Solvable G A r ∧ (∑ v, A v) = w.length+2 := by
  refine ⟨(fun v => w.support.count v) + pile x 1,?_,
    (detour_aux w).trans (Produces.move last),?_⟩
  · intro v
    have hv := List.nodup_iff_count_le_one.mp path.support_nodup v
    simp only [Pi.add_apply,pile]
    by_cases h : v = x
    · subst v
      simp
      omega
    rw [ite_eq_right h]
    by_cases hm : v ∈ w.support
    · have := occ v hm
      omega
    simp [List.count_eq_zero_of_not_mem hm]
  have h : ∀ l : List V, (∑ v, l.count v) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp [List.count_cons,sum_add_distrib,ih]
  simp [sum_add_distrib,pile,h]

#print axioms occupied_detour

/-- Two paths avoiding deleted vertices. An equal source is allowed
to send both pairs along one edge when adjacent to the root. -/
def PairAvoidance (G : SimpleGraph V) (r : V) (k : ℕ) : Prop :=
  ∀ (S : Finset V), r ∉ S → S.card ≤ k → ∀ x ∉ S, ∀ y ∉ S,
    x ≠ r → y ≠ r →
    ∃ (u : G.Walk x r) (v : G.Walk y r), u.IsPath ∧ v.IsPath ∧
      (∀ z ∈ u.support.dropLast, z ∈ v.support.dropLast → z = x ∧ x = y) ∧
      ∀ z, z ∈ u.support.dropLast ∨ z ∈ v.support.dropLast → z ∉ S ∧ z ≠ r

theorem packet_and_reserve (hg : Sufficient G p) (r : V) (D A : Config V)
    (fit : A ≤ D) (sol : Solvable G A r) (room : (∑ x, A x)+p ≤ ∑ x, D x) :
    Produces G D (pile r 2) := by
  let B := fun x => D x-A x
  have eq : A+B = D := funext fun x => Nat.add_sub_of_le (fit x)
  have big : p ≤ ∑ x, B x := by
    rw [← eq] at room
    simp only [Pi.add_apply,sum_add_distrib] at room
    omega
  have join : pile r 1 + pile r 1 = pile r 2 := by
    funext x
    by_cases hx : x = r <;> simp [pile,hx]
  rw [← eq,← join]
  exact sol.add (hg B big r)

/-- Small hole sets permit two occupied paths. A single packet of
bounded price suffices in the complementary range. -/
theorem prism_avoidance (hg : Sufficient G p) (r : V) (k d : ℕ)
    (avoid : PairAvoidance G r k) (budget : d+Fintype.card V ≤ p+k+4)
    (cheap : ∀ a : Config V, (∑ x, a x) = p+1 → a r = 0 →
      k+2 ≤ (univ.filter (fun x => a x = 0)).card →
      ∃ A : Config V, (∀ x, A x ≤ 2*a x-1) ∧ Solvable G A r ∧ (∑ x, A x) ≤ d)
    (C : Config (V × Bool)) (mass : 2*p ≤ ∑ x, (C (x,false) + C (x,true))) :
    Solvable (withClique G Bool) C (r,false) := by
  apply prism_two_test hg C r mass
  intro a ha
  let D := fun x => 2*a x-1
  let H := univ.filter fun x => a x = 0
  have count : (∑ x, D x) + Fintype.card V = 2*(p+1)+H.card := by
    have eq : H.card = ∑ x, if a x = 0 then 1 else 0 := by simp [H]
    have en : Fintype.card V = ∑ _x : V, (1:ℕ) := by simp
    rw [eq,en,← ha,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp [D]
    split <;> omega
  let _ : Nonempty V := ⟨r⟩
  have hn := order_le_sufficient hg
  change Produces G D (pile r 2)
  by_cases hr : a r = 0
  · by_cases many : k+2 ≤ H.card
    · obtain ⟨A,hA,sol,price⟩ := cheap a ha hr many
      exact packet_and_reserve hg r D A hA sol (by omega)
    have rh : r ∈ H := by simp [H,hr]
    have pos := card_pos.mpr ⟨r,rh⟩
    have enough : 3 ≤ ∑ x, (D x-1) := by
      have h : (∑ x, D x) ≤ (∑ x, (D x-1)) + Fintype.card V := by
        have en : Fintype.card V = ∑ _x : V, (1:ℕ) := by simp
        rw [en,← sum_add_distrib]
        exact sum_le_sum fun x _ => by omega
      omega
    obtain ⟨x,_,y,_,hx,hy,same⟩ := excess_supplies_pairs univ D enough
    have outside (z : V) (hz : 2 ≤ D z) : z ∉ H.erase r ∧ z ≠ r := by
      have ne : a z ≠ 0 := by dsimp [D] at hz; omega
      exact ⟨by simp [H,ne],fun h => ne (h ▸ hr)⟩
    obtain ⟨u,v,hu,hv,share,occ⟩ := avoid (H.erase r) (notMem_erase _ _)
      (by rw [card_erase_of_mem rh]; omega) x (outside x hx).1 y (outside y hy).1
        (outside x hx).2 (outside y hy).2
    apply two_paths_produce_pair u v hu hv share _ hx hy same
    intro z hz
    obtain ⟨out,ne⟩ := occ z hz
    have nz : a z ≠ 0 := fun e => out (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    dsimp [D]
    omega
  · apply packet_and_reserve hg r D (pile r 1) _ (Produces.of_le le_rfl)
    · simp [pile]
      omega
    intro x
    by_cases h : x = r <;> simp [pile,h,D]; omega

#print axioms prism_avoidance

/-- If every possible pair source outside the root neighborhood is
within one step of a center, pooling 2^length pairs caps the price. -/
theorem pooled_price (r m : V) (finish : G.Walk m r)
    (cover : ∀ v, v = m ∨ G.Adj v m ∨ G.Adj v r ∨ v = r)
    (D : Config V) (pairs : 2^finish.length ≤ ∑ v, D v/2) :
    ∃ A : Config V, A ≤ D ∧ Solvable G A r ∧ (∑ x, A x) ≤ 2*2^finish.length := by
  obtain ⟨a,b,eq,count⟩ := split_mass (fun v => D v/2) (2^finish.length) pairs
  let A : Config V := fun v => 2*a v
  have fit : A ≤ D := by
    intro v
    have h := congrFun eq v
    simp only [Pi.add_apply] at h
    dsimp [A]
    omega
  refine ⟨A,fit,?_,by simp [A,← mul_sum,count]⟩
  by_contra bad
  have send (v : V) : Produces G (pile v (A v)) (pile m (a v)) := by
    by_cases hv : a v = 0
    · apply Produces.of_le
      intro x
      simp [pile,hv]
    rcases cover v with e|e|e|e
    · subst v
      apply Produces.of_le
      intro x
      by_cases hx : x = m <;> simp [pile,hx,A]; omega
    · exact Produces.pairs e _
    · exfalso
      apply bad
      apply Produces.trans _ (Produces.move e)
      apply Produces.of_le
      intro x
      by_cases hx : x = v <;> simp [pile,hx,A]; omega
    · subst v
      exact (bad (root_present (by dsimp [A]; omega))).elim
  have joint := Produces.sum univ (fun v => pile v (A v))
    (fun v => pile m (a v)) (fun v _ => send v)
  have src : (∑ v, pile v (A v)) = A := by funext x; simp [pile]
  rw [src] at joint
  apply bad
  apply joint.trans
  apply Produces.trans _ (packets_along_walk finish 1)
  apply Produces.of_le
  intro x
  by_cases hx : x = m <;> simp [pile,hx,count]

theorem prism_meeting (hg : Sufficient G p) (r m : V) (finish : G.Walk m r)
    (cover : ∀ v, v = m ∨ G.Adj v m ∨ G.Adj v r ∨ v = r)
    (k : ℕ) (avoid : PairAvoidance G r k)
    (budget : 2*2^finish.length + Fintype.card V ≤ p+k+4)
    (C : Config (V × Bool)) (mass : 2*p ≤ ∑ x, (C (x,false) + C (x,true))) :
    Solvable (withClique G Bool) C (r,false) := by
  apply prism_avoidance hg r k (2*2^finish.length) avoid budget _ C mass
  intro a ha _ holes
  apply pooled_price r m finish cover (fun x => 2*a x-1)
  have eq : (∑ x, (2*a x-1)/2) + Fintype.card V =
      (∑ x, a x) + (univ.filter (fun x => a x = 0)).card := by
    have en : Fintype.card V = ∑ _x : V, (1:ℕ) := by simp
    have eh : (univ.filter (fun x => a x = 0)).card =
        ∑ x, if a x = 0 then 1 else 0 := by simp
    rw [en,eh,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split <;> omega
  omega

#print axioms pooled_price
#print axioms prism_meeting

/-- If the opposite layer misses the single-packet budget by only one,
any sufficiently large set of target-layer helpers has an occupied site. -/
theorem prism_helpers (hg : Sufficient G p)
    (C : Config (V × Bool)) (r : V)
    (mass : 2*p ≤ ∑ x, (C (x,false) + C (x,true)))
    (bad : ¬Solvable (withClique G Bool) C (r,false))
    (A : Config V) (fit : A ≤ fun v => C (v,true)) (sol : Solvable G A r)
    (short : p + (∑ v, A v) ≤ (∑ v, C (v,true)) + 1)
    (Q : Finset V) (big : Fintype.card V + (∑ v, A v) ≤ p + Q.card) :
    ∃ v ∈ Q, 0 < C (v,false) := by
  by_contra! empty
  have le : A ≤ compressed C true := by
    intro x
    have h : A x ≤ C (x,true) := fit x
    simp [compressed,sent]
    omega
  have low := prism_backward_price hg C r mass bad A le sol
  have ct : (∑ v, (C (v,false)+1)/2) + (∑ v, C (v,false)/2) =
      ∑ v, C (v,false) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by omega
  have cover : (∑ v, C (v,false)) + Q.card ≤
      Fintype.card V + 2*(∑ v, C (v,false)/2) := by
    have q : Q.card = ∑ v, if v ∈ Q then 1 else 0 := by simp
    have n : Fintype.card V = ∑ _v : V, (1:ℕ) := by simp
    rw [q,n,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    split
    · have := empty v (by assumption)
      omega
    · omega
  have hi : (∑ v, compressed C true v) < p + ∑ v, A v := by
    by_contra! enough
    have combine := packet_and_reserve hg r (compressed C true) A le sol (by omega)
    have h := combine.layer (⊤ : SimpleGraph Bool) true
    rw [layer_pile] at h
    exact bad ((compress_legal G C true).trans (h.trans
      (Produces.move (boxProd_adj_right.mpr ((top_adj true false).mpr (by decide))))))
  have eq : (∑ v, compressed C true v) =
      (∑ v, C (v,true)) + ∑ v, C (v,false)/2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp [compressed,sent,add_comm]
  omega

#print axioms prism_helpers
end Pebbling
