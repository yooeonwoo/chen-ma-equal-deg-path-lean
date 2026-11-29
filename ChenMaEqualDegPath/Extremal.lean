module

public import ChenMaEqualDegPath.UpperBounds
public import ChenMaEqualDegPath.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic

namespace ChenMaEqualDegPath

open SimpleGraph
open scoped Classical

public theorem extremal_attained (ℓ n : ℕ) :
    ∃ G : SimpleGraph (Fin n), ¬ HasEqualDegreePath G ℓ ∧
      G.edgeFinset.card = extremalEqualDegreePath ℓ n := by
  let S := {m : ℕ | ∃ G : SimpleGraph (Fin n), ¬ HasEqualDegreePath G ℓ ∧ G.edgeFinset.card = m}
  have hS : S.Nonempty := by
    refine ⟨_, ⊥, ?_, rfl⟩
    rintro ⟨u, v, p, _, _, hne, _⟩
    exact hne (reachable_bot.mp ⟨p⟩)
  have hfin : S.Finite := by
    apply (Set.finite_Iic (n.choose 2)).subset
    rintro m ⟨G, _, rfl⟩
    simpa using G.card_edgeFinset_le_card_choose_two
  exact hS.csSup_mem hfin

public theorem extremal_asymptotic_upper_bound (ℓ : ℕ) (hℓ : 6 ≤ ℓ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (extremalEqualDegreePath ℓ n : ℝ) ≤ (1 / 4 + ε) * (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := asymptotic_upper_bound ℓ hℓ ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨G, hG, he⟩ := extremal_attained ℓ n
  rw [← he]
  exact hN n hn G hG

/-- On even orders use the two unequally sized classes `m-1` and `m+1`.
On odd orders their sizes are consecutive. -/
public theorem odd_length_lower_all_orders {ℓ n : ℕ} (hℓ : Odd ℓ) (hn : 2 ≤ n) :
    n ^ 2 ≤ 4 * extremalEqualDegreePath ℓ n + 4 := by
  let m := n / 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hpar : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
  rcases hpar with he | ho
  · have h := bipartite_lower_bound (a := m - 1) (b := m + 1) (by omega) hℓ
    rw [show m - 1 + (m + 1) = n by omega] at h
    have heq : m - 1 + 1 = m := by omega
    nlinarith only [h, he, congrArg (fun t : ℕ => t ^ 2) he,
      congrArg (fun t : ℕ => t * (m + 1)) heq]
  · have h := odd_length_lower_bound ℓ hℓ m hm
    rw [← ho] at h
    nlinarith only [h, congrArg (fun t : ℕ => t ^ 2) ho]

public theorem odd_length_asymptotic_tight (ℓ : ℕ) (hℓ : Odd ℓ) (h₇ : 7 ≤ ℓ) :
    Filter.Tendsto (fun n : ℕ => (extremalEqualDegreePath ℓ n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hu⟩ := extremal_asymptotic_upper_bound ℓ (by omega) (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 2 (max M N), fun n hn => ?_⟩
  have hn' : 2 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hmn : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have hsmall : 1 < (n : ℝ) * ε := ((div_lt_iff₀ hε).mp hM).trans_le
    (mul_le_mul_of_nonneg_right hmn hε.le)
  have hpos : 0 < (n : ℝ)^2 := sq_pos_of_pos (by linarith)
  have hsmall' : 1 < (n : ℝ)^2 * ε := by
    nlinarith only [hsmall, mul_le_mul_of_nonneg_right hnr (by positivity : 0 ≤ (n : ℝ) * ε)]
  have hl : (n : ℝ)^2 ≤ 4 * (extremalEqualDegreePath ℓ n : ℝ) + 4 := by
    exact_mod_cast odd_length_lower_all_orders hℓ hn'
  have hh := hu n (by omega)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hdiv : 1 / 4 - ε < (extremalEqualDegreePath ℓ n : ℝ) / (n : ℝ)^2 :=
      (lt_div_iff₀ hpos).mpr (by nlinarith only [hl, hsmall'])
    linarith
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ hpos).mpr
    nlinarith only [hh, mul_pos hε hpos]

end ChenMaEqualDegPath
