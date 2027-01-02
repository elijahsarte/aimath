import TreeOddScalar

namespace Pebbling.RootTree
open Finset SimpleGraph
variable {W V : Type*} [DecidableEq W] [DecidableEq V] {H : SimpleGraph W}
    {T : Shape} {t : W}

/-- A rooted tree mapped into a partner graph. Vertices may coincide. -/
inductive Layout (H : SimpleGraph W) : Shape → W → Type _ where
  | tip (t : W) : Layout H .tip t
  | fork {n : ℕ} {f : Fin (n+1) → Shape} {t : W} (s : Fin (n+1) → W)
      (edges : ∀ i, H.Adj (s i) t) (kids : ∀ i, Layout H (f i) (s i)) :
      Layout H (.fork n f) t

def atColumn (x : V) : {T : Shape} → {t : W} → Layout H T t → Load T → Config (V × W)
  | _, t, .tip _, .tip y => pile (x,t) y
  | _, t, .fork _ _ l, .fork y c => pile (x,t) y + ∑ i, atColumn x (l i) (c i)

theorem column_split (x : V) (l : Layout H T t) {a b c : Load T} (h : Split a b c) :
    atColumn x l a = atColumn x l b + atColumn x l c := by
  induction h generalizing t with
  | tip u v =>
    cases l
    ext z
    simp [atColumn,pile,ite_add_ite]
  | fork u v parts ih =>
    cases l with
    | fork s e kids =>
      simp only [atColumn,fun i => ih i (kids i),sum_add_distrib]
      have eq : pile (x,t) (u+v) = pile (x,t) u + pile (x,t) v := by
        ext z
        by_cases hz : z = (x,t) <;> simp [pile,hz]
      rw [eq]
      ac_rfl

theorem column_greedy (G : SimpleGraph V) (x : V) (l : Layout H T t) (a : Load T) :
    Produces (G □ H) (atColumn x l a) (pile (x,t) (greedy a)) := by
  induction a generalizing t with
  | tip k =>
    cases l
    exact Produces.of_le le_rfl
  | @fork n f y c ih =>
    cases l with
    | fork s edges kids =>
      have send (i : Fin (n+1)) : Produces (G □ H) (atColumn x (kids i) (c i))
          (pile (x,t) (greedy (c i)/2)) := by
        have edge : (G □ H).Adj (x,s i) (x,t) := boxProd_adj_right.mpr (edges i)
        apply (ih i (kids i)).trans
        refine (Produces.of_le ?_).trans (Produces.pairs edge _)
        intro z
        by_cases hz : z = (x,s i) <;> simp [pile,hz]
        omega
      have h := (Produces.of_le (G := G □ H) (le_refl (pile (x,t) y))).add
        (Produces.sum univ _ _ (fun i _ => send i))
      apply h.trans
      apply Produces.of_le
      intro z
      by_cases hz : z = (x,t) <;> simp [pile,hz,greedy,Finset.sum_apply]

variable [Fintype V]

def layoutStock (l : Layout H T t) (a : V → Load T) :=
  ∑ x, atColumn x l (a x)

theorem pull_legal (G : SimpleGraph V) (l : Layout H T t) {u : W} (edge : H.Adj t u)
    {k : ℕ} {a b : V → Load T} (h : Pull k a b) :
    ∃ Q : Config V, (∑ x, Q x) = k ∧
      Produces (G □ H) (layoutStock l a) (layer u Q + layoutStock l b) := by
  induction h with
  | nil a =>
    refine ⟨0,by simp,Produces.of_le ?_⟩
    intro z
    simp [layer]
  | @cons k a b x y i split supply _ ih =>
    obtain ⟨Q,count,route⟩ := ih
    refine ⟨pile i 1 + Q,?_,?_⟩
    · simp only [Pi.add_apply,sum_add_distrib,count]
      simp [pile,Nat.add_comm]
    have first := column_greedy G i l x
    rw [supply] at first
    have send := first.trans (Produces.move (w := (i,u)) (boxProd_adj_right.mpr edge))
    have both := send.add route
    have eq : layoutStock l a = atColumn i l x + layoutStock l (Function.update a i y) := by
      unfold layoutStock
      rw [← add_sum_erase _ _ (mem_univ i),
          ← add_sum_erase univ (fun j => atColumn j l (Function.update a i y j)) (mem_univ i)]
      have rem := sum_congr (s₁ := univ.erase i)
        (f := fun j => atColumn j l (Function.update a i y j)) (g := fun j => atColumn j l (a j))
        rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
      rw [rem,Function.update_self,column_split i l split,add_assoc]
    rw [eq,layer_add,layer_pile,add_assoc]
    exact both

theorem fork_stock {n : ℕ} {f : Fin (n+1) → Shape} (s : Fin (n+1) → W)
    (edges : ∀ i, H.Adj (s i) t) (kids : ∀ i, Layout H (f i) (s i))
    (A : Config V) (a : ∀ i, V → Load (f i)) :
    layoutStock (.fork s edges kids) (fun x => .fork (A x) (fun i => a i x)) =
      layer t A + ∑ i, layoutStock (kids i) (a i) := by
  simp only [layoutStock,atColumn,sum_add_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun x i => atColumn x (kids i) (a i x))]
  congr 1
  ext ⟨x,j⟩
  by_cases e : j = t <;> simp [Finset.sum_apply,pile,layer,e]

end Pebbling.RootTree
#print axioms Pebbling.RootTree.column_greedy
#print axioms Pebbling.RootTree.pull_legal
#print axioms Pebbling.RootTree.fork_stock
