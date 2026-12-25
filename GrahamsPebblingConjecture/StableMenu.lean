import Init

namespace Pebbling.Layer.Stable

abbrev Point := Int × Int

/-- Capacities after subtracting base demands and adding the common shift. -/
def Covers (e t : Int) (xs : List Point) : Prop :=
  ∀ i : Int, 0 ≤ i → i ≤ e+t → ∃ a ∈ xs, i ≤ a.1+t ∧ e ≤ a.2+i

/-- Incoming split s. The recursive call starts just past the selected point. -/
def Path (ps : List Point) (e t : Int) : Nat → Int → Prop
  | 0, _ => False
  | h+1, s => ∃ a ∈ ps, s ≤ a.1+t ∧ e ≤ a.2+s ∧
      (e ≤ a.1 ∨ Path ps e t h (a.1+t+1))

theorem path_spec (ps : List Point) (e t : Int) (h : Nat) (s : Int)
    (hs : s ≤ e+t) :
    Path ps e t h s ↔ ∃ xs ⊆ ps, xs.length ≤ h ∧
      ∀ i : Int, s ≤ i → i ≤ e+t → ∃ a ∈ xs, i ≤ a.1+t ∧ e ≤ a.2+i := by
  induction h generalizing s with
  | zero =>
    rw [Path]
    constructor
    · exact False.elim
    · rintro ⟨xs,_,len,cov⟩
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      simpa using cov s (by omega) hs
  | succ h ih =>
    rw [Path]
    constructor
    · rintro ⟨a,ha,x,y,tail⟩
      by_cases done : e ≤ a.1
      · refine ⟨[a],by simpa,by simp,?_⟩
        intro i lo hi
        exact ⟨a,by simp,by omega,by omega⟩
      obtain ⟨xs,sub,len,cov⟩ := (ih (a.1+t+1) (by omega)).mp (tail.resolve_left done)
      refine ⟨a::xs,List.cons_subset.mpr ⟨ha,sub⟩,by simpa,?_⟩
      intro i lo hi
      by_cases r : i ≤ a.1+t
      · exact ⟨a,by simp,r,by omega⟩
      obtain ⟨b,hb,v,w⟩ := cov i (by omega) hi
      exact ⟨b,List.mem_cons_of_mem _ hb,v,w⟩
    · rintro ⟨xs,sub,len,cov⟩
      obtain ⟨a,ha,x,y⟩ := cov s (by omega) hs
      refine ⟨a,sub ha,x,y,?_⟩
      by_cases done : e ≤ a.1
      · exact Or.inl done
      obtain ⟨us,vs,rfl⟩ := List.append_of_mem ha
      apply Or.inr
      apply (ih _ (by omega)).mpr
      refine ⟨us ++ vs,?_,?_,?_⟩
      · intro b hb
        apply sub
        simp at hb ⊢
        exact hb.imp_right Or.inr
      · simp only [List.length_append,List.length_cons] at len ⊢
        omega
      · intro i lo hi
        obtain ⟨b,hb,v,w⟩ := cov i (by omega) hi
        have ne : b ≠ a := by intro eq; subst b; omega
        exact ⟨b,by simpa [ne] using hb,v,w⟩

/-- Bottleneck cost of extending a chain after reaching intercept x. -/
def Cost (ps : List Point) (e : Int) : Nat → Int → Int → Prop
  | 0, _, _ => False
  | h+1, x, c => ∃ a ∈ ps, x < a.1 ∧
      ((e ≤ a.1 ∧ c = e-x-a.2-1) ∨
       ∃ b, Cost ps e h a.1 b ∧ c = max (e-x-a.2-1) b)

theorem cost_spec (ps : List Point) (e t : Int) (h : Nat) (x : Int) :
    Path ps e t h (x+t+1) ↔ ∃ c, Cost ps e h x c ∧ c ≤ t := by
  induction h generalizing x with
  | zero => simp [Path,Cost]
  | succ h ih =>
    rw [Path]
    constructor
    · rintro ⟨a,ha,u,v,done|tail⟩
      · exact ⟨_,by rw [Cost]; exact ⟨a,ha,by omega,Or.inl ⟨done,rfl⟩⟩,by omega⟩
      obtain ⟨b,hb,le⟩ := (ih a.1).mp tail
      refine ⟨max (e-x-a.2-1) b,?_,by omega⟩
      rw [Cost]
      exact ⟨a,ha,by omega,Or.inr ⟨b,hb,rfl⟩⟩
    · rintro ⟨c,hc,le⟩
      rw [Cost] at hc
      obtain ⟨a,ha,u,v⟩ := hc
      rcases v with ⟨done,rfl⟩ | ⟨b,hb,rfl⟩
      · exact ⟨a,ha,by omega,by omega,Or.inl done⟩
      exact ⟨a,ha,by omega,by omega,Or.inr ((ih a.1).mpr ⟨b,hb,by omega⟩)⟩

theorem onset_iff (ps : List Point) (e t : Int) (h : Nat) (hn : 0 ≤ e+t) :
    (∃ xs ⊆ ps, xs.length ≤ h+1 ∧ Covers e t xs) ↔
    ∃ a ∈ ps, e ≤ a.2 ∧ -a.1 ≤ t ∧
      (e ≤ a.1 ∨ ∃ c, Cost ps e h a.1 c ∧ c ≤ t) := by
  unfold Covers
  rw [← path_spec ps e t (h+1) 0 hn, Path]
  simp only [cost_spec, Int.add_zero]
  constructor
  · rintro ⟨a,ha,x,y,z⟩
    exact ⟨a,ha,y,by omega,z⟩
  · rintro ⟨a,ha,y,x,z⟩
    exact ⟨a,ha,by omega,y,z⟩

end Pebbling.Layer.Stable
