import RelayNetwork
namespace Pebbling.Transport
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K L : Config V} {A : Finset V} {k : ℕ}

structure Tally (G : SimpleGraph V) (K L : Config V) (A : Finset V) (k : ℕ)
    (U B W : Config V) (g : V → V → ℕ) : Prop where
  stock : U ≤ K
  use : B ≤ L
  dest : ∀ i, i ∉ A → W i = 0
  single : (∑ i,U i) = k
  total : (∑ i,W i) = k
  legal : ∀ i j, ¬ G.Adj i j → g i j = 0
  arrive : ∀ i, (∑ j,g j i) = B i+W i
  depart : ∀ i, (∑ j,g i j) = U i+B i

theorem tally (flow : Sends (capacity G K L A) src dst k) :
    ∃ U B W g,Tally G K L A k U B W g := by
  obtain ⟨f,fit,bal⟩ := flow
  have nil (x y : Node V) (h : capacity G K L A x y = 0) : f x y = 0 := by
    have := fit x y
    omega
  have s (x) : f x src = 0 := by
    apply nil
    rcases x with (_|i)|(_|i) <;> rfl
  have t (x) : f dst x = 0 := by
    apply nil
    rcases x with (_|i)|(_|i) <;> rfl
  have ee (i j) : f (enter i) (enter j) = 0 := nil _ _ rfl
  have ll (i j) : f (leave i) (leave j) = 0 := nil _ _ rfl
  have se (i) : f src (enter i) = 0 := nil _ _ rfl
  have ld (i) : f (leave i) dst = 0 := nil _ _ rfl
  have sd : f src dst = 0 := nil _ _ rfl
  have cross (i j) : f (enter i) (leave j) =
      if i = j then f (enter i) (leave i) else 0 := by
    by_cases h : i = j
    · subst j; simp
    rw [ite_eq_right h]
    exact nil _ _ (by simp [capacity,h])
  have cast (x y : Node V) : ((f x y).toNat : ℤ) = f x y := Int.toNat_of_nonneg (fit x y).1
  refine ⟨fun i => (f src (leave i)).toNat,fun i => (f (enter i) (leave i)).toNat,
    fun i => (f (enter i) dst).toNat,fun i j => (f (leave i) (enter j)).toNat,?_⟩
  constructor
  · intro i
    have h := fit src (leave i)
    change 0 ≤ _ ∧ _ ≤ (K i : ℤ) at h
    change (f src (leave i)).toNat ≤ K i
    omega
  · intro i
    have h := fit (enter i) (leave i)
    simp [capacity,enter,leave] at h
    change (f (enter i) (leave i)).toNat ≤ L i
    unfold enter leave
    omega
  · intro i no
    rw [nil _ _ (by simp [capacity,no])]
    rfl
  · apply Int.ofNat_inj.mp
    simp only [Nat.cast_sum,cast]
    have e := bal src
    rw [netFlow,node_sum,node_sum] at e
    simpa [s,t,se,sd,show (src : Node V) ≠ dst by simp [src,dst]] using e
  · apply Int.ofNat_inj.mp
    simp only [Nat.cast_sum,cast]
    have e := bal dst
    rw [netFlow,node_sum,node_sum] at e
    simpa [s,t,ld,sd,show (dst : Node V) ≠ src by simp [src,dst]] using e
  · intro i j no
    rw [nil _ _ (by simp [capacity,no])]
    rfl
  · intro i
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_sum,Nat.cast_add,cast]
    have e := bal (enter i)
    rw [netFlow,node_sum,node_sum] at e
    have sum : (∑ j,f (enter i) (leave j)) = f (enter i) (leave i) := by
      exact sum_eq_single i (fun j _ ne => by rw [cross i j,ite_eq_right (Ne.symm ne)]) (by simp)
    simp [s,t,ee,se,sum,show enter i ≠ src by simp [enter,src],
      show enter i ≠ dst by simp [enter,dst]] at e
    omega
  intro i
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_sum,Nat.cast_add,cast]
  have e := bal (leave i)
  rw [netFlow,node_sum,node_sum] at e
  have sum : (∑ j,f (enter j) (leave i)) = f (enter i) (leave i) := by
    exact sum_eq_single i (fun j _ ne => by rw [cross j i,ite_eq_right ne]) (by simp)
  simp [s,t,ll,ld,sum,show leave i ≠ src by simp [leave,src],
    show leave i ≠ dst by simp [leave,dst]] at e
  omega

end Pebbling.Transport
#print axioms Pebbling.Transport.tally
