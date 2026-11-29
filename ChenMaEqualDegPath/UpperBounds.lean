module

public import ChenMaEqualDegPath.Counting
public import ChenMaEqualDegPath.LargeVertices
import Mathlib.Tactic

namespace ChenMaEqualDegPath

open SimpleGraph Finset

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

private theorem bound_of_paths {ℓ D C : ℕ} (E : Finset (Fin n))
    (hG : ¬ HasEqualDegreePath G ℓ) (hDn : D ≤ n) (hnD : n ≤ 2 * D)
    (hout : ∀ v ∉ E, G.degree v ≤ D)
    (reach : ∀ x ∉ E, ∀ y ∉ E, x ≠ y → n - D + C ≤ G.degree x →
      n - D + C ≤ G.degree y → ∃ p : G.Walk x y, p.IsPath ∧ p.length = ℓ) :
    4 * G.edgeFinset.card ≤ n ^ 2 + 4 * (E.card + C + 1) * n := by
  apply distinct_degrees_bound G E hDn hnD hout
  intro x hx y hy hdx hdy he
  by_contra hxy
  obtain ⟨p, hp, hl⟩ := reach x hx y hy hxy hdx hdy
  exact hG ⟨x, y, p, hp, hl, hxy, he⟩

private theorem pad {a b : ℕ} (hab : a ≤ b) : n ^ 2 + 4 * a * n ≤ n ^ 2 + 4 * b * n := by
  gcongr

private theorem even_bound_nat {k : ℕ} (hk : 3 ≤ k) (hG : ¬ HasEqualDegreePath G (2 * k)) :
    4 * G.edgeFinset.card ≤ n ^ 2 + 4 * (2 * k + 6) * n := by
  by_cases hn : k - 1 ≤ n
  · obtain ⟨B, D, hcard, hDn, hin, hout⟩ := top_degrees G (by omega : 0 < k - 1) hn
    by_cases hD : n + 2 * k + 2 ≤ 2 * D
    · have hb := bound_of_paths (C := k + 4) B hG hDn (by omega) hout (by
        intro x hx y hy hxy hdx hdy
        obtain ⟨p, hp, hl⟩ := large_vertices_paths_a B (by omega) hxy hx hy (by omega) hin
          (by omega) (by omega)
        exact ⟨p, hp, by omega⟩)
      exact hb.trans (pad (by omega))
    · exact (low_threshold_bound G B hout (by omega : 2 * D ≤ n + 2 * k + 2)).trans
        (pad (by omega))
  · have he := low_threshold_bound G (∅ : Finset (Fin n)) (D := n)
      (fun v _ => degree_le_order G v) (by omega : 2 * n ≤ n + 2 * k + 2)
    exact he.trans (pad (by simp; omega))

public theorem even_length_upper_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ¬ HasEqualDegreePath G (2 * k) → (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 + C * n := by
  refine ⟨(2 * k + 6 : ℕ), ?_⟩
  intro n G _ hG
  have h := even_bound_nat hk hG
  exact_mod_cast (show (G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 / 4 + (2 * k + 6 : ℕ) * (n : ℝ) by
    have hr : (4 : ℝ) * G.edgeFinset.card ≤ (n : ℝ)^2 + 4 * (2 * k + 6 : ℕ) * (n : ℝ) := by
      exact_mod_cast h
    linarith)

private theorem choose_with_pair {m : ℕ} {B : Finset (Fin n)} {f c : Fin n}
    (hf : f ∈ B) (hc : c ∈ B) (hm : 2 ≤ m) (hmB : m ≤ B.card) :
    ∃ A ⊆ B, A.card = m ∧ f ∈ A ∧ c ∈ A := by
  have hs : ({f, c} : Finset (Fin n)) ⊆ B := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact hf
    · exact mem_singleton.mp h ▸ hc
  have h₂ : ({f, c} : Finset (Fin n)).card ≤ m := (card_insert_le _ _).trans (by simpa using hm)
  obtain ⟨A, h₁, h₂, hA⟩ := exists_subsuperset_card_eq hs h₂ hmB
  exact ⟨A, h₂, hA, h₁ (by simp), h₁ (by simp)⟩

private theorem odd_bound {k m : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n)
    (hG : ¬ HasEqualDegreePath G (2 * k + 1)) :
    4 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 + 4 * ((m + k + 8 : ℕ) : ℝ) * n
      + 4 * (n : ℝ)^2 / m := by
  classical
  have fromNat (h : 4 * G.edgeFinset.card ≤ n^2 + 4 * (m + k + 8) * n) :
      4 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 + 4 * ((m + k + 8 : ℕ) : ℝ) * n
        + 4 * (n : ℝ)^2 / m := by
    have hr : 4 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 + 4 * ((m + k + 8 : ℕ) : ℝ) * n := by
      exact_mod_cast h
    exact hr.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨B, D, hcard, hDn, hin, hout⟩ := top_degrees G (by omega : 0 < m) hmn
  by_cases hD : n + 2 * k + 2 ≤ 2 * D
  swap
  · apply fromNat
    exact (low_threshold_bound G B hout (by omega : 2 * D ≤ n + 2 * k + 2)).trans
      (pad (by omega))
  by_cases hedge : ∃ f ∈ B, ∃ c ∈ B, G.Adj f c
  · obtain ⟨f, hf, c, hc, hfc⟩ := hedge
    obtain ⟨A, hAB, hA, hfA, hcA⟩ := choose_with_pair hf hc (by omega : 2 ≤ k) (by omega)
    apply fromNat
    apply (bound_of_paths (C := k + 4) B hG hDn (by omega) hout ?_).trans (pad (by omega))
    intro x hx y hy hxy hdx hdy
    obtain ⟨p, hp, hl⟩ := large_vertices_paths_b A hxy (fun h => hx (hAB h))
      (fun h => hy (hAB h)) (by omega) (fun v hv => hin v (hAB hv)) (by omega) (by omega)
      ⟨f, hfA, c, hcA, hfc⟩
    exact ⟨p, hp, by omega⟩
  let X := shared_neighbors G B
  by_cases hi : ∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w
  · have h := shared_independent_bound G B (by omega) hDn hin hout hi
    rw [hcard] at h
    have hmk : (m : ℝ) ≤ ((m + k + 8 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ m + k + 8 by omega)
    exact h.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmk (by norm_num : (0 : ℝ) ≤ 4)) (by positivity)) _) _)
  push Not at hi
  obtain ⟨a, ha, d, hd, had⟩ := hi
  have hs (z : Fin n) (hz : z ∈ X) : 1 < (B.bipartiteBelow G.Adj z).card :=
    (mem_filter.mp hz).2
  obtain ⟨f, hf', _, _, _⟩ := one_lt_card.mp (hs a ha)
  obtain ⟨c₁, h₁, c₂, h₂, hne⟩ := one_lt_card.mp (hs d hd)
  obtain ⟨c, hc', hfc⟩ : ∃ c ∈ B.bipartiteBelow G.Adj d, f ≠ c := by
    by_cases h : f = c₁
    · exact ⟨c₂, h₂, h ▸ hne⟩
    · exact ⟨c₁, h₁, h⟩
  obtain ⟨hf, hfa⟩ := mem_filter.mp hf'
  obtain ⟨hc, hcd⟩ := mem_filter.mp hc'
  have haB : a ∉ B := fun h => hedge ⟨f, hf, a, h, hfa⟩
  have hdB : d ∉ B := fun h => hedge ⟨c, hc, d, h, hcd⟩
  obtain ⟨A, hAB, hA, hfA, hcA⟩ := choose_with_pair hf hc (by omega : 2 ≤ k - 1) (by omega)
  let E := insert a (insert d B)
  have hE (z : Fin n) : z ∉ E ↔ z ≠ a ∧ z ≠ d ∧ z ∉ B := by simp [E, not_or]
  have hcardE : E.card ≤ m + 2 := by
    have h₁ := card_insert_le a (insert d B)
    have h₂ := card_insert_le d B
    dsimp [E]; omega
  apply fromNat
  apply (bound_of_paths (C := k + 4) E hG hDn (by omega)
    (fun v hv => hout v ((hE v).mp hv).2.2) ?_).trans (pad (by omega))
  intro x hx y hy hxy hdx hdy
  obtain ⟨hxa, hxd, hxB⟩ := (hE _).mp hx
  obtain ⟨hya, hyd, hyB⟩ := (hE _).mp hy
  obtain ⟨p, hp, hl⟩ := large_vertices_paths_c_of_disjoint A hxy (fun h => hxB (hAB h))
    (fun h => hyB (hAB h)) (by omega) (fun v hv => hin v (hAB hv)) (by omega) (by omega)
    ⟨f, hfA, c, hcA, hfc, a, d, fun h => haB (hAB h), fun h => hdB (hAB h),
      hxa, hya, hxd, hyd, hfa, had, hcd.symm⟩
  exact ⟨p, hp, by omega⟩

public theorem asymptotic_upper_bound (ℓ : ℕ) (hℓ : 6 ≤ ℓ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ¬ HasEqualDegreePath G ℓ → (G.edgeFinset.card : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2 := by
  let k := ℓ / 2
  have hk : 3 ≤ k := by dsimp [k]; omega
  obtain ⟨a, ha⟩ := exists_nat_gt (2 / ε)
  let m := max a k + 1
  have hkm : k ≤ m := by dsimp [m]; omega
  have ham : a ≤ m := by dsimp [m]; omega
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmε : 2 ≤ (m : ℝ) * ε :=
    ((div_lt_iff₀ hε).mp ha).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ham) hε.le)
  let C := m + k + 8
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C : ℝ) / ε)
  refine ⟨max N m, ?_⟩
  intro n hn G inst hG
  have hNn : N ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hnε : 2 * (C : ℝ) ≤ (n : ℝ) * ε :=
    ((div_lt_iff₀ hε).mp hN).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hNn) hε.le)
  have hbound : 4 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 + 4 * (C : ℝ) * n
      + 4 * (n : ℝ)^2 / m := by
    have hpar : ℓ = 2 * k ∨ ℓ = 2 * k + 1 := by dsimp [k]; omega
    rcases hpar with he | ho
    · rw [he] at hG
      have hi := (even_bound_nat hk hG).trans (pad (show 2 * k + 6 ≤ C by dsimp [C]; omega))
      have hr : 4 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 + 4 * (C : ℝ) * n := by exact_mod_cast hi
      exact hr.trans (le_add_of_nonneg_right (by positivity))
    · rw [ho] at hG
      exact odd_bound hk hkm hmn hG
  have hfrac : 4 * (n : ℝ)^2 / m ≤ 2 * ε * (n : ℝ)^2 := by
    apply (div_le_iff₀ hm).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hmε (sq_nonneg (n : ℝ))]
  nlinarith only [hbound, hfrac, mul_le_mul_of_nonneg_right hnε (Nat.cast_nonneg (α := ℝ) n)]

end ChenMaEqualDegPath
