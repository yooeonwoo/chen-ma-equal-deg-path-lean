module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Instances.Real.Lemmas

open scoped Classical

namespace ChenMaEqualDegPath

/-- A simple path of the prescribed length whose distinct endpoints have equal degree. -/
@[expose] public def HasEqualDegreePath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : ℕ) : Prop :=
  ∃ (u v : V) (p : G.Walk u v),
    p.IsPath ∧ p.length = ℓ ∧ u ≠ v ∧ G.degree u = G.degree v

/-- Maximum number of edges among the admissible graphs on a fixed vertex set. -/
@[expose] public noncomputable def extremalEqualDegreePath (ℓ n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ HasEqualDegreePath G ℓ ∧ G.edgeFinset.card = m}

end ChenMaEqualDegPath
