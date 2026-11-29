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

public theorem asymptotic_upper_bound (ℓ : ℕ) (hℓ : 6 ≤ ℓ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ¬ HasEqualDegreePath G ℓ → (G.edgeFinset.card : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2 := by sorry

public theorem even_length_upper_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ¬ HasEqualDegreePath G (2 * k) → (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 + C * n := by sorry

public theorem odd_length_lower_bound (ℓ : ℕ) (hℓ : Odd ℓ) (m : ℕ) (_hm : 1 ≤ m) :
    m ^ 2 + m ≤ extremalEqualDegreePath ℓ (2 * m + 1) := by sorry

public theorem odd_length_asymptotic_tight (ℓ : ℕ) (hℓ : Odd ℓ) (h₇ : 7 ≤ ℓ) :
    Filter.Tendsto (fun n : ℕ => (extremalEqualDegreePath ℓ n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4)) := by sorry

end ChenMaEqualDegPath
