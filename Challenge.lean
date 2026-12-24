module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section
namespace MO519804
universe u

def dominates {V : Type u} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x : V, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

theorem domination_matching {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (ht : G.CliqueFree 3) :
    ∃ (D : Finset V) (M : G.Subgraph), dominates G D ∧
      (∀ E : Finset V, dominates G E → D.card ≤ E.card) ∧
      M.IsMatching ∧ (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      D.card + G.minDegree ≤ M.edgeSet.ncard + 2 := by sorry

theorem prescribed_vertex {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (ht : G.CliqueFree 3) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      ∀ u : V, ∃ A : Finset V, u ∉ A ∧
        (∀ x : V, x ≠ u → ¬ G.Adj u x → x ∈ A ∨ ∃ y ∈ A, G.Adj x y) ∧
        A.card + G.minDegree ≤ M.edgeSet.ncard + 1 := by sorry

end MO519804
