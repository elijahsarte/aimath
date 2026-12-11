module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! R01: finite simple graphs with canonical undirected edges. -/
namespace OverfullConjecture

abbrev Edge (n : ℕ) := Fin n × Fin n

structure Graph (n : ℕ) where
  edges : Finset (Edge n)
  ordered : ∀ e ∈ edges, e.1 < e.2

def Touch {n : ℕ} (e f : Edge n) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

def degree {n : ℕ} (G : Graph n) (v : Fin n) : ℕ :=
  (G.edges.filter (fun e => e.1 = v ∨ e.2 = v)).card

def delta {n : ℕ} (G : Graph n) : ℕ :=
  Finset.univ.sup (degree G)

def inside {n : ℕ} (G : Graph n) (S : Finset (Fin n)) : Finset (Edge n) :=
  G.edges.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

def Colorable {n : ℕ} (G : Graph n) (k : ℕ) : Prop :=
  ∃ c : (↥G.edges) → Fin k,
    ∀ e f : ↥G.edges, e ≠ f → Touch e.val f.val → c e ≠ c f

def OverfullAt {n : ℕ} (G : Graph n) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  k * (S.card / 2) < (inside G S).card

def HasOverfull {n : ℕ} (G : Graph n) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), OverfullAt G k S

def ConjectureAt (n : ℕ) : Prop :=
  ∀ G : Graph n, n < 3 * delta G →
    (Colorable G (delta G) ↔ ¬ HasOverfull G (delta G))

def Conjecture : Prop := ∀ n : ℕ, ConjectureAt n

def ConverseAt (n : ℕ) : Prop :=
  ∀ G : Graph n, n < 3 * delta G →
    ¬ HasOverfull G (delta G) → Colorable G (delta G)

-- These are open targets, not assumed declarations.
def AsymptoticConverse : Prop := ∃ N : ℕ, ∀ n ≥ N, ConverseAt n

def FiniteConverse (N : ℕ) : Prop := ∀ n < N, ConverseAt n

end OverfullConjecture
