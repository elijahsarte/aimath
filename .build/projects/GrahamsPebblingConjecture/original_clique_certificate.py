"""Generate dependency-ordered Lean proofs for eight-vertex profile covers."""
from collections import deque
from functools import lru_cache
from itertools import groupby

from finite_checks import LEMKE, adjacency, solver
from prism_seed import minimal


def route(rows, root, demand, stock, solve):
    dist = {root: 0}
    queue = deque([root])
    while queue:
        v = queue.popleft()
        for x in rows[v]:
            if x not in dist:
                dist[x] = dist[v] + 1
                queue.append(x)
    arcs = sorted(((x, y) for x, ys in enumerate(rows) for y in ys),
                  key=lambda a: (dist[a[1]] - dist[a[0]], dist[a[1]], a))
    moves = []
    while stock[root] < demand:
        for x, y in arcs:
            if stock[x] >= 2:
                nxt = list(stock)
                nxt[x] -= 2
                nxt[y] += 1
                if solve(tuple(nxt)):
                    stock = tuple(nxt)
                    moves.append((x, y))
                    break
        else:
            raise ValueError(("Missing plan", root, demand, stock))
    return "[" + ",".join(f"⟨{x},{y},{len(list(g))}⟩" for (x,y), g in groupby(moves)) + "]"


def cap(q):
    return "⟨" + ",".join(map(str, q)) + "⟩"


def generate(root, demand):
    rows = adjacency(8, ((a-1, b-1) for a,b in LEMKE[0]))
    n = 7 + demand
    solve = solver(rows, root, demand)
    encode = tuple if demand == 1 else minimal
    prefix = f"L{root}D{demand}"
    exceptional = (0, 0, 0, 1, 5, 1, 1, 1) if (root,demand) == (1,2) else None
    prop = f"goal originalLemke {root} {demand} C"
    if exceptional:
        prop += f" ∨ C = read {cap(exceptional)}"
    output = [f"namespace {prefix}", f"def P (C : Stock) : Prop := {prop}"]
    idx = 0

    @lru_cache(None)
    def witness(w):
        if exceptional == w:
            term = f"Or.inr (same_mass C {cap(w)} le h)"
        else:
            moves = route(rows, root, demand, encode(w), solve)
            term = (f"route (G := originalLemke) (r := {root}) (n := {demand}) "
                    f"{cap(w)} {moves} (by decide) C le")
            if exceptional:
                term = f"Or.inl ({term})"
        name = f"win{len(output)}"
        arg = "h" if exceptional == w else "_h"
        output.append(f"private theorem {name} (C : Stock) ({arg} : (∑ x, C x) = {n}) "
                      f"(le : read {cap(w)} ≤ C) : P C := {term}")
        return name

    @lru_cache(None)
    def visit(q):
        nonlocal idx
        if sum(q) < n:
            term = f"prune {cap(q)} (by decide)"
        else:
            w = list(q)
            if solve(encode(q)):
                for i in sorted(range(8), key=q.__getitem__):
                    lo, hi = -1, w[i]
                    while hi > lo+1:
                        w[i] = (lo+hi)//2
                        if solve(encode(w)):
                            hi = w[i]
                        else:
                            lo = w[i]
                    w[i] = hi
            elif q != exceptional:
                raise ValueError((root, demand, q))
            win = witness(tuple(w))
            children = [visit(q[:i]+(a-1,)+q[i+1:]) if a else "True.intro"
                        for i,a in enumerate(w)]
            term = f"cut {cap(q)} {cap(w)} {win} " + " ".join(children)
        idx += 1
        name = f"box{idx}"
        output.append(f"private theorem {name} : Cover {n} P {cap(q)} := {term}")
        return name

    final = visit((n,)*8)
    output.append(f"theorem complete (C : Stock) (h : (∑ x, C x) = {n}) : P C := "
                  f"finish {n} P {final} C h")
    output.append(f"end {prefix}")
    solve.cache_clear()
    visit.cache_clear()
    witness.cache_clear()
    return "\n".join(output)+"\n"


HEADER = """import BoxRoutes
namespace Pebbling.Box
"""

def seeds():
    from finite_checks import prism
    import re
    rows = prism(adjacency(8, ((a-1,b-1) for a,b in LEMKE[0])))
    solve = solver(rows, 1, 1)
    data = (0,)*8 + (0,0,0,1,9,1,1,1)
    if solve(data):
        raise ValueError("Unexpected base route")

    def site(i):
        return f"({i%8},{'true' if i>=8 else 'false'})"

    text = """
abbrev badUnits : Stock := read ⟨0,0,0,1,5,1,1,1⟩
abbrev Prism := withClique originalLemke Bool
abbrev initial := prismStock 0 (oddCore badUnits)
local instance : DecidableRel Prism.Adj := by
  intro x y
  rw [SimpleGraph.boxProd_adj]
  simp only [SimpleGraph.top_adj]
  infer_instance

def seedCheck (z : Fin 8 × Bool) (plan : List (MoveBatch (Fin 8 × Bool))) : Bool :=
  match replayBatches Prism (initial + pile z 1) plan with
  | none => false
  | some D => decide (1 ≤ D (1,false))

theorem seedSound (z : Fin 8 × Bool) (plan : List (MoveBatch (Fin 8 × Bool)))
    (h : seedCheck z plan = true) : Solvable Prism (initial + pile z 1) (1,false) := by
  unfold seedCheck at h
  split at h
  · contradiction
  next D ok => exact replay_batches_solves plan ok (of_decide_eq_true h)

theorem allSeeds (z : Fin 8 × Bool) : Solvable Prism (initial + pile z 1) (1,false) := by
  obtain ⟨x,b⟩ := z
  cases b <;> fin_cases x
"""
    for i in range(16):
        stock = tuple(a+(j==i) for j,a in enumerate(data))
        plan = route(rows, 1, 1, stock, solve)
        plan = re.sub(r"⟨(\d+),(\d+),", lambda m: "⟨"+site(int(m[1]))+","+site(int(m[2]))+",", plan)
        text += f"  · exact seedSound {site(i)} {plan} (by decide)\n"
    return text


def conclude():
    text = """
theorem baseEight (r : Fin 8) (C : Stock) (large : 8 ≤ ∑ x, C x) :
    Solvable originalLemke C r := by
  obtain ⟨D,le,h⟩ := subconfig_of_size C 8 large
  apply (Produces.of_le le).trans
  fin_cases r
"""
    for i in range(8):
        text += f"  · exact L{i}D1.complete D h\n"
    text += """
theorem onlyException (r : Fin 8) (u : Stock) (mass : (∑ x, u x) = 9)
    (fail : ¬ Produces originalLemke (oddCore u) (pile r 2)) : r = 1 ∧ u = badUnits := by
  fin_cases r
"""
    for i in range(8):
        if i == 1:
            text += "  · exact ⟨rfl, (L1D2.complete u mass).resolve_left fail⟩\n"
        else:
            text += f"  · exact (fail (L{i}D2.complete u mass)).elim\n"
    return text + """
theorem original_all_cliques {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] :
    HasPebblingNumber (withClique originalLemke I) (8 * Fintype.card I) := by
  constructor
  · intro C large ⟨r,t⟩
    apply odd_core_seed_clique (d := 0) (r := r) (G := originalLemke)
      (fun D h => baseEight r D (by simpa using h)) _ C t
    · rw [Nat.mul_comm]; simpa using large
    intro u h fail T E enough
    obtain ⟨rfl,rfl⟩ := onlyException r u (by simpa using h) fail
    have weight : (∑ x, oddCore badUnits x) = 13 := by
      have eq : (Finset.univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
      rw [eq]
      simp [Finset.sum_insert,oddCore,badUnits,read]
    rw [weight,Fintype.card_fin] at enough
    have pos : ∃ z, 0 < prismStock T E z := by
      by_contra! no
      have et : T = 0 := funext fun x => Nat.eq_zero_of_le_zero (no (x,false))
      have ee : E = 0 := funext fun x => Nat.eq_zero_of_le_zero (no (x,true))
      simp [et,ee] at enough
    obtain ⟨z,hz⟩ := pos
    apply Produces.trans _ (allSeeds z)
    apply Produces.of_le
    have stock : pile z 1 ≤ prismStock T E := by
      intro x
      by_cases eq : x = z <;> simp [pile,eq]
      exact hz
    intro x
    have hx := stock x
    cases x with
    | mk v b =>
      cases b <;> simp [initial,prismStock] at hx ⊢ <;> omega
  · intro p h
    simpa only [Fintype.card_prod,Fintype.card_fin] using order_le_sufficient h

end Pebbling.Box
#print axioms Pebbling.Box.original_all_cliques
"""


if __name__ == "__main__":
    print(HEADER + seeds() + "".join(generate(r, d) for r in range(8) for d in (1,2))
          + conclude())
