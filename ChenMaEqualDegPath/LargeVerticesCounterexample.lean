module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic

/-! A family of counterexamples to Lemma 2.1(c) as printed in arXiv:2605.09798. -/

open SimpleGraph

namespace ChenMaEqualDegPath.Counterexample

variable {r : ℕ}

public def part : Fin 4 ⊕ Fin r → Fin 3
  | .inl i => if i.val < 2 then 0 else 1
  | .inr _ => 2

/-- The complete tripartite graph with parts of sizes two, two, and `r`. -/
public def tripartite (r : ℕ) : SimpleGraph (Fin 4 ⊕ Fin r) where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ => fun h => h rfl⟩

public instance (r : ℕ) : DecidableRel (tripartite r).Adj :=
  fun u v => inferInstanceAs (Decidable (part u ≠ part v))

private theorem degree_small (i : Fin 4) :
    r ≤ (tripartite r).degree (.inl i) := by
  let s : Finset (Fin 4 ⊕ Fin r) := Finset.univ.map Function.Embedding.inr
  have hs : s ⊆ (tripartite r).neighborFinset (.inl i) := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    rw [SimpleGraph.mem_neighborFinset]
    change (if i.val < 2 then (0 : Fin 3) else 1) ≠ 2
    split <;> decide
  simpa [s] using Finset.card_le_card hs

/-- Count the edges along a walk by counting incidences with the four vertices
outside the large independent part. Each edge has at least one such incidence. -/
private theorem count_inside {u v : Fin 4 ⊕ Fin r} (p : (tripartite r).Walk u v) :
    p.length + u.isLeft.toNat + v.isLeft.toNat ≤ 2 * p.support.countP Sum.isLeft := by
  induction p with
  | @nil w =>
    cases w <;> simp [Walk.support]
  | @cons a b c hab q ih =>
    have he : 1 ≤ a.isLeft.toNat + b.isLeft.toNat := by
      cases a <;> cases b <;> simp_all [tripartite, part]
    simp only [Walk.length_cons, Walk.support_cons, List.countP_cons]
    cases ha : a.isLeft <;> simp_all <;> omega

private theorem path_length_bound {i j : Fin 4}
    (p : (tripartite r).Walk (.inl i) (.inl j)) (hp : p.IsPath) :
    p.length ≤ 6 := by
  let s : Finset (Fin 4 ⊕ Fin r) := Finset.univ.map Function.Embedding.inl
  have hsub : (p.support.filter Sum.isLeft).toFinset ⊆ s := by
    intro v hv
    have hv' := (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
    cases v with
    | inl a => exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩
    | inr a => simp at hv'
  have hl := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hp.support_nodup.filter _)] at hl
  have hc := count_inside p
  simp [s] at hl
  simp [List.countP_eq_length_filter] at hc
  omega

/-- Every `r ≥ 12` supplies an instance of Lemma 2.1(c) with `n = r + 4`,
`k = 3`, `t = 2`, and `D = r`. The asserted length is seven. -/
public theorem large_vertices_paths_c_counterexample (r : ℕ) (hr : 12 ≤ r) :
    let G := tripartite r
    let B : Finset (Fin 4 ⊕ Fin r) := {.inl 0, .inl 1}
    let x : Fin 4 ⊕ Fin r := .inl 2
    let y : Fin 4 ⊕ Fin r := .inl 3
    let n := Fintype.card (Fin 4 ⊕ Fin r)
    B.card = 2 ∧ n + 2 * (3 + 1) ≤ 2 * r ∧
    (∀ b ∈ B, r ≤ G.degree b) ∧ x ∉ B ∧ y ∉ B ∧ x ≠ y ∧
    n - r + B.card + 4 ≤ G.degree x ∧ n - r + B.card + 4 ≤ G.degree y ∧
    (∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ ∃ a a', G.Adj b₁ a ∧ G.Adj a a' ∧ G.Adj a' b₂) ∧
    ¬ ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * B.card + 3 := by
  dsimp only
  have hb : ({Sum.inl 0, Sum.inl 1} : Finset (Fin 4 ⊕ Fin r)).card = 2 := by
    simp
  rw [hb, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  refine ⟨rfl, by omega, ?_, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro b hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
    rcases hb' with rfl | rfl <;> exact degree_small _
  · exact (by omega : 4 + r - r + 2 + 4 ≤ r).trans (degree_small _)
  · exact (by omega : 4 + r - r + 2 + 4 ≤ r).trans (degree_small _)
  · exact ⟨.inl 0, by simp, .inl 1, by simp, by simp, .inl 2, .inr ⟨0, by omega⟩,
      by change (0 : Fin 3) ≠ 1; decide, by change (1 : Fin 3) ≠ 2; decide,
      by change (2 : Fin 3) ≠ 0; decide⟩
  · rintro ⟨p, hp, hl⟩
    have := path_length_bound p hp
    omega

end ChenMaEqualDegPath.Counterexample
