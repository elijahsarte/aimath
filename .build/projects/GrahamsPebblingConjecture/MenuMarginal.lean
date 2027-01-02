import MenuPriority

namespace Pebbling.Layer.Stable

variable {e t : Int} {xs : List Point} {ss ys zs : List Int} {k m : Nat}

def PeakAt (e t : Int) (xs : List Point) (ss : List Int) (k : Nat) (i : Int) :=
  i ≤ e+t ∧ demand i ss = depth e t i xs + k

theorem Admit.peak (h : Admit e t xs ss ys k) (pos : 0 < k) :
    ∃ i, PeakAt e t xs ss k i := by
  rcases h.invariant.2 with ⟨_,zero⟩ | ⟨i,hi,tight,eq⟩
  · omega
  · exact ⟨i,hi,by rw [eq i (Int.le_refl _),tight]⟩

private theorem extra (a : Point) (i : Int) :
    depth e t i (a :: xs) =
      (if i ≤ a.1+t ∧ e ≤ a.2+i then 1 else 0) + depth e t i xs := rfl

/-- One purchase saves at most one rejection. All tied peaks matter. -/
theorem Admit.marginal {a : Point} (old : Admit e t xs ss ys k)
    (new : Admit e t (a :: xs) ss zs m) :
    m ≤ k ∧ k ≤ m+1 ∧
    (m < k ↔ 0 < k ∧ ∀ i, PeakAt e t xs ss k i → i ≤ a.1+t ∧ e ≤ a.2+i) := by
  have bound : m ≤ k := by
    by_cases pos : 0 < m
    · obtain ⟨i,hi,eq⟩ := new.peak pos
      have := old.attains.bound i hi
      rw [extra] at eq
      omega
    · omega
  refine ⟨bound,?_,?_⟩
  · by_cases pos : 0 < k
    · obtain ⟨i,hi,eq⟩ := old.peak pos
      have h := new.attains.bound i hi
      rw [extra] at h
      split at h <;> omega
    · omega
  constructor
  · intro lt
    refine ⟨by omega,fun i ⟨hi,eq⟩ => ?_⟩
    have h := new.attains.bound i hi
    rw [extra] at h
    split at h <;> omega
  · rintro ⟨pos,hit⟩
    by_cases lt : m < k
    · exact lt
    obtain ⟨i,hi,eq⟩ := new.peak (by omega)
    have h := old.attains.bound i hi
    rw [extra] at eq
    have yes := hit i ⟨hi,by omega⟩
    rw [ite_eq_left yes] at eq
    omega

private theorem increasing (us : List Int) {i j : Int} (ij : i ≤ j) :
    demand i (us ++ ss) + demand j ss ≤ demand j (us ++ ss) + demand i ss := by
  induction us with
  | nil => simp [Nat.add_comm]
  | cons u us ih =>
    simp only [List.cons_append]
    change (if u ≤ i then 1 else 0) + demand i (us ++ ss) + _ ≤
      (if u ≤ j then 1 else 0) + demand j (us ++ ss) + _
    split <;> split <;> omega

/-- If a later peak lies left of an old one, both are peaks at both times. -/
theorem peak_exchange {us : List Int} {i j : Int}
    (old : Admit e t xs ss ys k) (later : Admit e t xs (us ++ ss) zs m)
    (p : PeakAt e t xs ss k j) (q : PeakAt e t xs (us ++ ss) m i) (ij : i ≤ j) :
    PeakAt e t xs ss k i ∧ PeakAt e t xs (us ++ ss) m j := by
  obtain ⟨hj,b⟩ := p
  obtain ⟨hi,c⟩ := q
  have := increasing (ss := ss) us ij
  have l := old.attains.bound i hi
  have r := later.attains.bound j hj
  exact ⟨⟨hi,by omega⟩,⟨hj,by omega⟩⟩

/-- Prefixes benefiting from one fixed purchase form a single interval. -/
theorem marginal_interval {us vs y z w : List Int} {a : Point} {n l r q : Nat}
    (A : Admit e t xs ss ys k)
    (B : Admit e t xs (us ++ ss) zs m)
    (C : Admit e t xs (vs ++ (us ++ ss)) y n)
    (D : Admit e t (a :: xs) ss z l)
    (E : Admit e t (a :: xs) (us ++ ss) w r)
    {u : List Int} (F : Admit e t (a :: xs) (vs ++ (us ++ ss)) u q)
    (left : l < k) (right : q < n) : r < m := by
  obtain ⟨pos,h⟩ := (A.marginal D).2.2.mp left
  obtain ⟨pos',g⟩ := (C.marginal F).2.2.mp right
  obtain ⟨j,p⟩ := A.peak pos
  obtain ⟨b,f⟩ := C.peak pos'
  apply (B.marginal E).2.2.mpr
  constructor
  · have bound := B.attains.bound j p.1
    have eq := p.2
    simp only [demand,List.map_append,List.sum_append] at bound eq
    omega
  intro i pi
  constructor
  · by_cases bi : b ≤ i
    · exact (g i (peak_exchange B C pi f bi).2).1
    · have := (g b f).1
      omega
  · by_cases ij : i ≤ j
    · exact (h i (peak_exchange A B p pi ij).1).2
    · have := (h j p).2
      omega

end Pebbling.Layer.Stable
