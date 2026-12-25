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


EXCEPTIONS = (
    {1: (0,0,0,1,5,1,1,1)},
    {0: (0,0,1,5,1,0,1,1)},
    {0: (0,0,1,5,1,0,1,1), 1: (0,0,0,1,1,1,1,5)},
)


def generate(root, demand, index=0):
    rows = adjacency(8, ((a-1, b-1) for a,b in LEMKE[index]))
    n = 7 + demand
    solve = solver(rows, root, demand)
    encode = tuple if demand == 1 else minimal
    prefix = f"L{root}D{demand}"
    exceptional = EXCEPTIONS[index].get(root) if demand == 2 else None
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


HEADER = """import BoxProduct
namespace Pebbling.Box
open SimpleGraph
"""

def seeds(index, root):
    from finite_checks import prism
    import re
    rows = prism(adjacency(8, ((a-1,b-1) for a,b in LEMKE[index])))
    solve = solver(rows, root, 1)
    data = (0,)*8 + minimal(EXCEPTIONS[index][root])
    if solve(data):
        raise ValueError("Unexpected base route")

    def site(i):
        return f"({i%8},{'true' if i>=8 else 'false'})"

    text = """
namespace SeedROOT
abbrev badUnits : Stock := read UNITS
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
  | some D => decide (1 ≤ D (ROOT,false))

theorem seedSound (z : Fin 8 × Bool) (plan : List (MoveBatch (Fin 8 × Bool)))
    (h : seedCheck z plan = true) : Solvable Prism (initial + pile z 1) (ROOT,false) := by
  unfold seedCheck at h
  split at h
  · contradiction
  next D ok => exact replay_batches_solves plan ok (of_decide_eq_true h)

theorem allSeeds (z : Fin 8 × Bool) : Solvable Prism (initial + pile z 1) (ROOT,false) := by
  obtain ⟨x,b⟩ := z
  cases b <;> fin_cases x
"""
    for i in range(16):
        stock = tuple(a+(j==i) for j,a in enumerate(data))
        plan = route(rows, root, 1, stock, solve)
        plan = re.sub(r"⟨(\d+),(\d+),", lambda m: "⟨"+site(int(m[1]))+","+site(int(m[2]))+",", plan)
        text += f"  · exact seedSound {site(i)} {plan} (by decide)\n"
    text += "end SeedROOT\n"
    return text.replace("ROOT", str(root)).replace("UNITS", cap(EXCEPTIONS[index][root]))


def conclude(index):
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
theorem seedCases (r : Fin 8) (u : Stock) (mass : (∑ x, u x) = 9)
    (fail : ¬ Produces originalLemke (oddCore u) (pile r 2)) :
    (∑ x, oddCore u x) = 13 ∧ ∀ z, Solvable (withClique originalLemke Bool)
      (prismStock 0 (oddCore u) + pile z 1) (r,false) := by
  fin_cases r
"""
    for i in range(8):
        if i in EXCEPTIONS[index]:
            text += f"""  · have eq := (L{i}D2.complete u mass).resolve_left fail
    rw [eq]
    refine ⟨?_, Seed{i}.allSeeds⟩
    have sites : (Finset.univ : Finset (Fin 8)) = {{0,1,2,3,4,5,6,7}} := by decide
    rw [sites]
    simp [Finset.sum_insert,oddCore,read]
"""
        else:
            text += f"  · exact (fail (L{i}D2.complete u mass)).elim\n"
    return text + """
theorem all_universal_targets {I : Type*} [Fintype I] [DecidableEq I]
    {H : SimpleGraph I} (t : I) (center : ∀ i, i ≠ t → H.Adj i t)
    (C : Config (Fin 8 × I)) (large : 8 * Fintype.card I ≤ ∑ x, C x) (r : Fin 8) :
    Solvable (originalLemke □ H) C (r,t) :=
  universal_root baseEight seedCases t center C large r

theorem original_all_cliques {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] :
    HasPebblingNumber (withClique originalLemke I) (8 * Fintype.card I) := by
  constructor
  · intro C large ⟨r,t⟩
    exact all_universal_targets t (fun i hi => (SimpleGraph.top_adj i t).mpr hi) C large r
  · intro p h
    simpa only [Fintype.card_prod,Fintype.card_fin] using order_le_sufficient h

"""


def module(index):
    graph = "originalLemke" if index == 0 else f"lemke{index}"
    intro = HEADER
    if index:
        edges = [(a-1,b-1) for a,b in LEMKE[index]]
        intro += f"""
def edges{index} : List (Fin 8 × Fin 8) := {edges}
private theorem noLoops{index} : ∀ x : Fin 8, (x,x) ∉ edges{index} := by decide
def {graph} : SimpleGraph (Fin 8) where
  Adj x y := (x,y) ∈ edges{index} ∨ (y,x) ∈ edges{index}
  symm := ⟨by intro x y h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by intro x h; exact h.elim (noLoops{index} x) (noLoops{index} x)⟩
instance : DecidableRel {graph}.Adj := by
  intro x y
  unfold {graph}
  infer_instance
"""
    body = "".join(seeds(index, root) for root in EXCEPTIONS[index])
    body += "".join(generate(r,d,index) for r in range(8) for d in (1,2))
    body += conclude(index)
    name = f"Graph{index}"
    return (intro + f"namespace {name}\n" + body.replace("originalLemke", graph)
            + f"end {name}\nend Pebbling.Box\n"
            + f"#print axioms Pebbling.Box.{name}.all_universal_targets\n"
            + f"#print axioms Pebbling.Box.{name}.original_all_cliques\n")


if __name__ == "__main__":
    import sys
    print(module(int(sys.argv[1]) if len(sys.argv) > 1 else 0))
