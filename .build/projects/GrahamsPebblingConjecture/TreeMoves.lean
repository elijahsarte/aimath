import TreeScalar

namespace Pebbling.RootTree
open Finset

inductive Load : Shape → Type where
  | tip (x : ℕ) : Load .tip
  | fork {n : ℕ} {f : Fin (n+1) → Shape} (x : ℕ)
      (kids : ∀ i, Load (f i)) : Load (.fork n f)

variable {T : Shape}

def greedy : {T : Shape} → Load T → ℕ
  | _, .tip x => x
  | _, .fork x c => x + ∑ i, greedy (c i) / 2

def mass : {T : Shape} → Load T → ℕ
  | _, .tip x => x
  | _, .fork x c => x + ∑ i, mass (c i)

def topStock : {T : Shape} → Load T → ℕ
  | _, .tip x => x
  | _, .fork x _ => x

def addTop : {T : Shape} → Load T → ℕ → Load T
  | _, .tip x, z => .tip (x+z)
  | _, .fork x c, z => .fork (x+z) c

theorem greedy_add (a : Load T) (z : ℕ) : greedy (addTop a z) = greedy a + z := by
  cases a <;> simp [greedy,addTop,Nat.add_right_comm]

theorem load_profile (a : Load T) : Profile T (mass a) (greedy a) := by
  induction a with
  | tip x => exact .tip x
  | fork x c ih => exact .fork x ih

theorem realize {s y : ℕ} (h : Profile T s y) :
    ∃ a : Load T, mass a = s ∧ greedy a = y := by
  induction h with
  | tip x => exact ⟨.tip x,rfl,rfl⟩
  | fork x below ih =>
    choose c hm hg using ih
    exact ⟨.fork x c,by simp [mass,hm],by simp [greedy,hg]⟩

/-- Tree moves and any horizontal edge between siblings. -/
inductive Step : {T : Shape} → Load T → Load T → Prop where
  | inside {n : ℕ} {f : Fin (n+1) → Shape} (x : ℕ)
      {c d : ∀ i, Load (f i)} (j : Fin (n+1))
      (move : Step (c j) (d j)) (rest : ∀ i, i ≠ j → d i = c i) :
      Step (.fork x c) (.fork x d)
  | up {n : ℕ} {f : Fin (n+1) → Shape} (x : ℕ)
      {c d : ∀ i, Load (f i)} (j : Fin (n+1))
      (take : c j = addTop (d j) 2) (rest : ∀ i, i ≠ j → d i = c i) :
      Step (.fork x c) (.fork (x+1) d)
  | down {n : ℕ} {f : Fin (n+1) → Shape} (x : ℕ)
      {c d : ∀ i, Load (f i)} (j : Fin (n+1))
      (give : d j = addTop (c j) 1) (rest : ∀ i, i ≠ j → d i = c i) :
      Step (.fork (x+2) c) (.fork x d)
  | side {n : ℕ} {f : Fin (n+1) → Shape} (x : ℕ)
      {c d : ∀ i, Load (f i)} (j k : Fin (n+1)) (ne : j ≠ k)
      (take : c j = addTop (d j) 2) (give : d k = addTop (c k) 1)
      (rest : ∀ i, i ≠ j → i ≠ k → d i = c i) :
      Step (.fork x c) (.fork x d)

theorem step_bound {a b : Load T} (h : Step a b) : greedy b ≤ greedy a := by
  induction h with
  | inside x j move rest ih =>
    simp only [greedy]
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro i _
    by_cases e : i = j
    · subst i; omega
    · rw [rest i e]
  | @up n f x c d j take rest =>
    simp only [greedy]
    rw [← add_sum_erase _ _ (mem_univ j),
        ← add_sum_erase univ (fun i => greedy (c i) / 2) (mem_univ j)]
    have eq := sum_congr (s₁ := univ.erase j) (f := fun i => greedy (d i)/2)
      (g := fun i => greedy (c i)/2) rfl fun i hi => by rw [rest i (mem_erase.mp hi).1]
    rw [eq,take,greedy_add]
    omega
  | @down n f x c d j give rest =>
    simp only [greedy]
    rw [← add_sum_erase _ _ (mem_univ j),
        ← add_sum_erase univ (fun i => greedy (c i) / 2) (mem_univ j)]
    have eq := sum_congr (s₁ := univ.erase j) (f := fun i => greedy (d i)/2)
      (g := fun i => greedy (c i)/2) rfl fun i hi => by rw [rest i (mem_erase.mp hi).1]
    rw [eq,give,greedy_add]
    omega
  | @side n f x c d j k ne take give rest =>
    simp only [greedy]
    have hk : k ∈ univ.erase j := mem_erase.mpr ⟨ne.symm,mem_univ k⟩
    rw [← add_sum_erase _ _ (mem_univ j),
        ← add_sum_erase univ (fun i => greedy (c i) / 2) (mem_univ j),
        ← add_sum_erase _ _ hk,← add_sum_erase _ (fun i => greedy (c i)/2) hk]
    have eq := sum_congr (s₁ := (univ.erase j).erase k) (f := fun i => greedy (d i)/2)
      (g := fun i => greedy (c i)/2) rfl fun i hi => by
        simp only [mem_erase] at hi
        rw [rest i hi.2.1 hi.1]
    rw [eq,take,give,greedy_add,greedy_add]
    omega

theorem greedy_lower (a : Load T) : topStock a ≤ greedy a := by
  cases a <;> simp [topStock,greedy]

theorem take_pair (a : Load T) (h : 2 ≤ topStock a) :
    ∃ b : Load T, a = addTop b 2 ∧ mass a = mass b + 2 := by
  cases a with
  | tip x =>
    simp only [topStock] at h
    exact ⟨.tip (x-2),by simp [addTop,Nat.sub_add_cancel h],by simp [mass,Nat.sub_add_cancel h]⟩
  | fork x c =>
    simp only [topStock] at h
    refine ⟨.fork (x-2) c,by simp [addTop,Nat.sub_add_cancel h],?_⟩
    simp only [mass]
    omega

inductive Toward : {T : Shape} → Load T → Load T → Prop where
  | inside {n : ℕ} {f : Fin (n+1) → Shape} (x : ℕ)
      {c d : ∀ i, Load (f i)} (j : Fin (n+1))
      (move : Toward (c j) (d j)) (rest : ∀ i, i ≠ j → d i = c i) :
      Toward (.fork x c) (.fork x d)
  | up {n : ℕ} {f : Fin (n+1) → Shape} (x : ℕ)
      {c d : ∀ i, Load (f i)} (j : Fin (n+1))
      (take : c j = addTop (d j) 2) (rest : ∀ i, i ≠ j → d i = c i) :
      Toward (.fork x c) (.fork (x+1) d)

theorem upward_legal {a b : Load T} (h : Toward a b) : Step a b := by
  induction h with
  | inside x j _ rest ih => exact .inside x j ih rest
  | up x j take rest => exact .up x j take rest

theorem advance (a : Load T) (gap : topStock a < greedy a) :
    ∃ b, Toward a b ∧ mass b < mass a ∧ greedy b = greedy a := by
  induction a with
  | tip => simp [topStock,greedy] at gap
  | @fork n f x c ih =>
    simp only [topStock,greedy] at gap
    have ex : ∃ j, 2 ≤ greedy (c j) := by
      by_contra! neg
      have z : (∑ i, greedy (c i)/2) = 0 :=
        sum_eq_zero fun i _ => Nat.div_eq_of_lt (neg i)
      omega
    obtain ⟨j,hj⟩ := ex
    have changeOne (v : Load (f j)) (g : ℕ) (old : greedy (c j) / 2 = greedy v / 2 + g)
        (sm : mass v + g < mass (c j))
        (leg : Toward (.fork x c) (.fork (x+g) (Function.update c j v))) :
        ∃ b, Toward (.fork x c) b ∧ mass b < mass (.fork x c) ∧
          greedy b = greedy (.fork x c) := by
      refine ⟨_,leg,?_,?_⟩
      · simp only [mass]
        rw [← add_sum_erase _ _ (mem_univ j),
            ← add_sum_erase univ (fun i => mass (c i)) (mem_univ j)]
        have eq := sum_congr (s₁ := univ.erase j) (f := fun i => mass (Function.update c j v i))
          (g := fun i => mass (c i)) rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
        rw [eq,Function.update_self]
        omega
      · simp only [greedy]
        rw [← add_sum_erase _ _ (mem_univ j),
            ← add_sum_erase univ (fun i => greedy (c i)/2) (mem_univ j)]
        have eq := sum_congr (s₁ := univ.erase j) (f := fun i => greedy (Function.update c j v i)/2)
          (g := fun i => greedy (c i)/2) rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
        rw [eq,Function.update_self]
        omega
    by_cases enough : 2 ≤ topStock (c j)
    · obtain ⟨v,e,m⟩ := take_pair (c j) enough
      apply changeOne v 1 (by rw [e,greedy_add]; omega) (by omega)
      exact .up x j (by rw [Function.update_self,e]) fun i ne => Function.update_of_ne ne _ _
    obtain ⟨v,move,sm,eq⟩ := ih j (by omega)
    apply changeOne v 0 (by rw [eq,Nat.add_zero]) sm
    exact .inside x j (by rw [Function.update_self]; exact move)
      fun i ne => Function.update_of_ne ne _ _

theorem greedy_reachable (a : Load T) :
    ∃ b, Relation.ReflTransGen Toward a b ∧ topStock b = greedy a := by
  by_cases gap : topStock a < greedy a
  · obtain ⟨c,step,sm,eq⟩ := advance a gap
    obtain ⟨b,path,out⟩ := greedy_reachable c
    exact ⟨b,.head step path,out.trans eq⟩
  exact ⟨a,.refl,le_antisymm (greedy_lower a) (not_lt.mp gap)⟩
termination_by mass a

theorem legal_threshold (T : Shape) (k N : ℕ)
    (R : Load T → Load T → Prop)
    (allow : ∀ {a b}, Toward a b → R a b)
    (onlyMoves : ∀ {a b}, R a b → Step a b) :
    (∀ a : Load T, N ≤ mass a → ∃ b, Relation.ReflTransGen R a b ∧ k+1 ≤ topStock b) ↔
    waste T + 2^height T * k < N := by
  rw [← threshold]
  constructor
  · intro h s y profile le
    obtain ⟨a,rfl,rfl⟩ := realize profile
    obtain ⟨b,path,enough⟩ := h a le
    have mono : greedy b ≤ greedy a := by
      clear enough
      induction path with
      | refl => exact le_rfl
      | tail _ last ih => exact (step_bound (onlyMoves last)).trans ih
    exact enough.trans ((greedy_lower b).trans mono)
  · intro h a le
    obtain ⟨b,path,eq⟩ := greedy_reachable a
    have reach : Relation.ReflTransGen R a b := by
      clear eq
      induction path with
      | refl => exact .refl
      | tail _ last ih => exact .tail ih (allow last)
    exact ⟨b,reach,eq.symm ▸ h _ _ (load_profile a) le⟩

end Pebbling.RootTree
#print axioms Pebbling.RootTree.legal_threshold
