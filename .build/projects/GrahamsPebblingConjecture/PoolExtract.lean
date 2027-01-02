import GatewayBudget
import TripleWays
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}

theorem extract_plain (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (D : Config V) (a b : ℕ) {i u v : I} (eu : H.Adj i u) (ev : H.Adj i v)
    (stock : p+a+b ≤ ceilingMass D) :
    ∃ A B : Config V, (∑ x, A x) = a ∧ (∑ x, B x) = b ∧
      Produces (G □ H) (layer i D) (layer u A + layer v B) := by
  have h := expensive_pair_mass D
  have ord := order_le_rooted_sufficient r base
  obtain ⟨Q,fit,size⟩ := subconfig_of_size (fun x => D x / 2) (a+b)
    (by change a+b ≤ pairMass D; omega)
  obtain ⟨A,le,count⟩ := subconfig_of_size Q a (by omega)
  let B := Q-A
  have eq : A+B=Q := by ext x; exact Nat.add_sub_of_le (le x)
  have sizeB : (∑ x, B x) = b := by
    rw [← eq] at size
    simp only [Pi.add_apply,sum_add_distrib,count] at size
    omega
  have send (Y : Config V) (j : I) (e : H.Adj i j) :
      Produces (G □ H) (layer i (Y+Y)) (layer j Y) := by
    have step (x : V) : (G □ H).Adj (x,i) (x,j) := boxProd_adj_right.mpr e
    have out := Produces.sum univ _ _ fun x _ => Produces.pairs (step x) (Y x)
    have src : (∑ x, pile (x,i) (2*Y x)) = layer i (Y+Y) := by
      ext ⟨y,k⟩
      by_cases h : k = i <;> simp [Finset.sum_apply,pile,layer,h,two_mul]
    have dst : (∑ x, pile (x,j) (Y x)) = layer j Y := by
      ext ⟨y,k⟩
      by_cases h : k = j <;> simp [Finset.sum_apply,pile,layer,h]
    rwa [src,dst] at out
  have both := (send A u eu).add (send B v ev)
  rw [← layer_add] at both
  refine ⟨A,B,count,sizeB,(Produces.of_le ?_).trans both⟩
  intro ⟨x,k⟩
  have hi : Q x ≤ D x/2 := fit x
  have add : A x + B x = Q x := congrFun eq x
  by_cases e : k = i <;> simp [layer,e]
  omega

variable [Fintype I]

theorem pool_extract (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (C : Config (V × I)) (L : Finset I) {i j u v : I}
    (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j)
    (adj : ∀ k ∈ L, H.Adj k u ∧ H.Adj k v)
    (heavy : ∀ k ∈ L, p < layerCost C k)
    (a b : ℕ) (room : a+b+2 ≤ ∑ k ∈ L, (layerCost C k - p)) :
    ∃ A B : Config V, (∑ x,A x) = a ∧ (∑ x,B x) = b ∧
      Produces (G □ H) (∑ k ∈ L,layer k (fiberAt C k))
        ((pile (r,u) 1 + pile (r,v) 1) + (layer u A + layer v B)) := by
  obtain ⟨P,Q,pa,qb,le,li,lj,off⟩ := gateway_allocation L i j hi hj ne _ p a b heavy room
  let R (k : I) := (if k = i then pile (r,u) 1 else 0) + (if k = j then pile (r,v) 1 else 0)
  have pick (k : I) : ∃ A B : Config V, (∑ x,A x) = P k ∧ (∑ x,B x) = Q k ∧
      (k ∈ L → Produces (G □ H) (layer k (fiberAt C k)) (R k + (layer u A + layer v B))) := by
    by_cases hk : k ∈ L
    · obtain ⟨e,f⟩ := adj k hk
      by_cases ki : k = i
      · subst k
        obtain ⟨A,B,s,d,w⟩ := extract_gateway base two (fiberAt C i) (P i) (Q i) e f li
        exact ⟨A,B,s,d,fun _ => by simpa [R,ne] using w⟩
      by_cases kj : k = j
      · subst k
        obtain ⟨B,A,d,s,w⟩ := extract_gateway base two (fiberAt C j) (Q j) (P j) f e
          (by change _ < layerCost C j; omega)
        exact ⟨A,B,s,d,fun _ => by simpa [R,ki,add_comm (layer v B)] using w⟩
      obtain ⟨A,B,s,d,w⟩ := extract_plain base (fiberAt C k) (P k) (Q k) e f
        (by change _ ≤ layerCost C k; have := le k; have := heavy k hk; omega)
      exact ⟨A,B,s,d,fun _ => by simpa [R,ki,kj] using w⟩
    have := off k hk
    exact ⟨0,0,by simp; omega,by simp; omega,fun h => (hk h).elim⟩
  choose A B sa sb win using pick
  have all := Produces.sum L _ _ win
  have la (U : I → Config V) (z : I) : (∑ k ∈ L,layer z (U k)) = layer z (∑ k ∈ L,U k) := by
    ext ⟨x,y⟩
    by_cases e : y = z <;> simp [layer,e,Finset.sum_apply]
  have total (U : I → Config V) (F : I → ℕ) (s : ∀ k,(∑ x,U k x) = F k)
      (zero : ∀ k, k ∉ L → F k = 0) : (∑ x,(∑ k ∈ L,U k) x) = ∑ k,F k := by
    simp only [Finset.sum_apply]
    rw [sum_comm]
    simp_rw [s]
    exact sum_subset (subset_univ _) fun k _ hk => zero k hk
  refine ⟨_,_,(total A P sa (fun k hk => by have := off k hk; omega)).trans pa,
    (total B Q sb (fun k hk => by have := off k hk; omega)).trans qb,?_⟩
  simpa only [R,sum_add_distrib,la,sum_ite_eq',hi,hj,ite_true] using all
end Pebbling
#print axioms Pebbling.pool_extract
