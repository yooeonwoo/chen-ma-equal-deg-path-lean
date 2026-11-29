module

public import ChenMaEqualDegPath.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

namespace ChenMaEqualDegPath

open SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

public theorem degree_le_order (v : Fin n) : G.degree v ≤ n := by
  simpa using (G.degree_lt_card_verts v).le

/-- A prescribed number of the highest-degree vertices, breaking ties arbitrarily. -/
public theorem top_degrees {m : ℕ} (_hm : 0 < m) (hmn : m ≤ n) :
    ∃ (B : Finset (Fin n)) (D : ℕ), B.card = m ∧ D ≤ n ∧
      (∀ v ∈ B, D ≤ G.degree v) ∧ ∀ v ∉ B, G.degree v ≤ D := by
  classical
  let A (d : ℕ) := univ.filter fun v => d ≤ G.degree v
  let P (d : ℕ) := m ≤ (A d).card
  let D := Nat.findGreatest P n
  have h₀ : P 0 := by simpa [P, A] using hmn
  have hD : P D := Nat.findGreatest_spec (Nat.zero_le n) h₀
  have hDn : D ≤ n := Nat.findGreatest_le n
  have hnext : (A (D + 1)).card ≤ m := by
    by_cases h : D + 1 ≤ n
    · have := Nat.findGreatest_is_greatest (P := P) (n := n) (k := D + 1) (by omega) h
      exact (Nat.le_of_lt (Nat.lt_of_not_ge this))
    · have he : A (D + 1) = ∅ := by
        ext v
        simp [A]
        have := degree_le_order G v
        omega
      simp [he]
  have inc : A (D + 1) ⊆ A D := by
    intro v hv
    simp [A] at hv ⊢
    omega
  obtain ⟨B, h₁, h₂, hB⟩ := exists_subsuperset_card_eq inc hnext hD
  refine ⟨B, D, hB, hDn, fun v hv => (mem_filter.mp (h₂ hv)).2, ?_⟩
  intro v hv
  by_contra! h
  exact hv (h₁ (mem_filter.mpr ⟨mem_univ _, h⟩))

public theorem degree_sum_on (U B : Finset (Fin n)) {D : ℕ}
    (hout : ∀ v ∉ B, G.degree v ≤ D) :
    ∑ v ∈ U, G.degree v ≤ U.card * D + B.card * n := by
  classical
  have h₁ : ∑ v ∈ U, G.degree v ≤ ∑ v ∈ U, (D + if v ∈ B then n else 0) := by
    apply sum_le_sum
    intro v _
    by_cases hv : v ∈ B
    · simp only [hv, ↓reduceIte]
      have := degree_le_order G v
      omega
    · simpa [hv] using hout v hv
  rw [sum_add_distrib, ← sum_filter] at h₁
  have inc : U.filter (· ∈ B) ⊆ B := fun _ h => (mem_filter.mp h).2
  simp only [sum_const, smul_eq_mul] at h₁
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_right n (card_le_card inc)) _)

public theorem low_threshold_bound (B : Finset (Fin n)) {D k : ℕ}
    (hout : ∀ v ∉ B, G.degree v ≤ D) (h : 2 * D ≤ n + 2 * k + 2) :
    4 * G.edgeFinset.card ≤ n ^ 2 + 4 * (B.card + k + 2) * n := by
  have hs := degree_sum_on G univ B hout
  rw [G.sum_degrees_eq_twice_card_edges, card_univ, Fintype.card_fin] at hs
  have hd := Nat.mul_le_mul_left n h
  nlinarith

/-- Distinct degrees above the complementary threshold pay only the sum of
the consecutive excesses from one to `2D-n`. -/
public theorem distinct_degrees_bound (E : Finset (Fin n)) {D C : ℕ}
    (hDn : D ≤ n) (hnD : n ≤ 2 * D) (hout : ∀ v ∉ E, G.degree v ≤ D)
    (hinj : ∀ x ∉ E, ∀ y ∉ E, n - D + C ≤ G.degree x → n - D + C ≤ G.degree y →
      G.degree x = G.degree y → x = y) :
    4 * G.edgeFinset.card ≤ n ^ 2 + 4 * (E.card + C + 1) * n := by
  classical
  let L := n - D
  let T := D - L
  let S := univ.filter (fun v => v ∉ E ∧ L + C ≤ G.degree v)
  let excess (v : Fin n) := G.degree v - L
  have hs (v : Fin n) : v ∈ S ↔ v ∉ E ∧ L + C ≤ G.degree v := by simp [S]
  have hL : L ≤ D := by dsimp [L]; omega
  have hT : 2 * L + T = n := by dsimp [L, T]; omega
  have hbound : T ≤ n := by dsimp [T]; omega
  have inj : Set.InjOn excess S := by
    intro x hx y hy he
    obtain ⟨hx₁, hx₂⟩ := (hs _).mp hx
    obtain ⟨hy₁, hy₂⟩ := (hs _).mp hy
    apply hinj x hx₁ y hy₁ hx₂ hy₂
    dsimp [excess] at he
    omega
  have inc : S.image excess ⊆ range (T + 1) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    have := hout v ((hs _).mp hv).1
    simp only [mem_range, excess, T]
    omega
  have hex : ∑ v ∈ S, excess v ≤ ∑ i ∈ range (T + 1), i := by
    calc
      _ = ∑ i ∈ S.image excess, i := (sum_image (f := id) inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inc (by intros; omega)
  have hsum : ∑ v, G.degree v ≤
      ∑ v : Fin n, ((L + C) + (if v ∈ E then n else 0) + (if v ∈ S then excess v else 0)) := by
    apply sum_le_sum
    intro v _
    by_cases hv : v ∈ E
    · have := degree_le_order G v
      simp only [hv, ↓reduceIte]
      omega
    · by_cases hv' : v ∈ S
      · have := (hs v).mp hv'
        simp [hv, hv', excess]; omega
      · have hh : ¬ L + C ≤ G.degree v := fun h => hv' ((hs v).mpr ⟨hv, h⟩)
        simp [hv, hv']; omega
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin, filter_mem_eq_inter, univ_inter] at hsum
  have htri := sum_range_id_mul_two (T + 1)
  simp only [Nat.add_sub_cancel] at htri
  have hquad : 2 * n * L + n * T = n ^ 2 := by
    calc _ = n * (2 * L + T) := by ring
         _ = _ := by rw [hT]; ring
  nlinarith only [hsum, hex, htri, hquad, Nat.mul_le_mul_right T hbound,
    hbound, Nat.zero_le (E.card * n), Nat.zero_le (C * n), Nat.zero_le n]

/-- An independent set forces every edge to have an endpoint in its complement. -/
private theorem cover_bound (X : Finset (Fin n)) (hind : ∀ v ∈ X, ∀ w ∈ X, ¬ G.Adj v w) :
    G.edgeFinset.card ≤ ∑ v ∈ Xᶜ, G.degree v := by
  have hd (v : Fin n) (hv : v ∈ X) :
      (Xᶜ.bipartiteAbove G.Adj v) = G.neighborFinset v := by
    ext w
    simp only [mem_bipartiteAbove, mem_compl, mem_neighborFinset, and_iff_right_iff_imp]
    exact fun h hw => hind v hv w hw h
  have hs : ∑ v ∈ X, G.degree v ≤ ∑ v ∈ Xᶜ, G.degree v := by
    calc
      _ = ∑ v ∈ X, (Xᶜ.bipartiteAbove G.Adj v).card :=
        sum_congr rfl fun v hv => by rw [hd v hv, card_neighborFinset_eq_degree]
      _ = ∑ w ∈ Xᶜ, (X.bipartiteBelow G.Adj w).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ _ := sum_le_sum fun w _ => card_le_card (fun v hv =>
        (G.mem_neighborFinset _ _).mpr (G.adj_comm v w |>.mp (Finset.mem_filter.mp hv).2))
  have hh := G.sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl X] at hh
  omega

/-- Vertices with at least two neighbors among the chosen high-degree vertices. -/
@[expose] public def shared_neighbors (B : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => 2 ≤ (B.bipartiteBelow G.Adj v).card

/-- If the shared neighbors are independent, their complement is a vertex cover.
The error from estimating their number is at most one incidence per vertex. -/
public theorem shared_independent_bound {D : ℕ} (B : Finset (Fin n))
    (hm : 0 < B.card) (hDn : D ≤ n) (hin : ∀ v ∈ B, D ≤ G.degree v)
    (hout : ∀ v ∉ B, G.degree v ≤ D)
    (hind : ∀ v ∈ shared_neighbors G B, ∀ w ∈ shared_neighbors G B, ¬ G.Adj v w) :
    4 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 + 4 * B.card * n + 4 * (n : ℝ)^2 / B.card := by
  let X := shared_neighbors G B
  have hdegree (b : Fin n) : univ.bipartiteAbove G.Adj b = G.neighborFinset b := by
    ext v
    simp
  have hcount : B.card * D ≤ X.card * B.card + n := by
    calc
      _ = ∑ _b ∈ B, D := by simp
      _ ≤ ∑ b ∈ B, (univ.bipartiteAbove G.Adj b).card :=
        sum_le_sum fun b hb => by simpa [hdegree] using hin b hb
      _ = ∑ v, (B.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ v : Fin n, ((if v ∈ X then B.card else 0) + 1) := by
        apply sum_le_sum
        intro v _
        by_cases hv : v ∈ X
        · have := card_le_card (filter_subset (G.Adj · v) B)
          change (B.bipartiteBelow G.Adj v).card ≤ B.card at this
          simp [hv]; omega
        · have hl : ¬ 2 ≤ (B.bipartiteBelow G.Adj v).card := fun h =>
            hv (mem_filter.mpr ⟨mem_univ _, h⟩)
          simp [hv]; omega
      _ = _ := by simp [sum_add_distrib]
  have hcover := cover_bound G X hind
  have hu := degree_sum_on G Xᶜ B hout
  have he := hcover.trans hu
  have hX : X.card + Xᶜ.card = n := by simp
  have hXR : (X.card : ℝ) + Xᶜ.card = n := by exact_mod_cast hX
  have hR : (G.edgeFinset.card : ℝ) ≤ (Xᶜ.card : ℝ) * D + B.card * n := by exact_mod_cast he
  have hcR : (B.card : ℝ) * D ≤ (X.card : ℝ) * B.card + n := by exact_mod_cast hcount
  have hmR : (0 : ℝ) < B.card := by exact_mod_cast hm
  have hdR : (D : ℝ) ≤ n := by exact_mod_cast hDn
  have huR : (D : ℝ) ≤ X.card + n / (B.card : ℝ) := by
    field_simp [hmR.ne']
    linarith
  have hp := mul_le_mul_of_nonneg_right huR (by positivity : 0 ≤ (D : ℝ))
  have hnlim := mul_le_mul_of_nonneg_left hdR (by positivity : 0 ≤ (n : ℝ) / B.card)
  have hs := sq_nonneg ((n : ℝ) - 2 * D)
  rw [show (4 : ℝ) * n ^ 2 / B.card = 4 * (n / (B.card : ℝ)) * n by ring]
  nlinarith [congrArg (· * (D : ℝ)) hXR]

end ChenMaEqualDegPath
