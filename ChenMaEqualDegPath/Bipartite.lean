module

public import ChenMaEqualDegPath.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

namespace ChenMaEqualDegPath

open SimpleGraph
open scoped Classical

variable {n : ℕ}

/-- The complete bipartite graph with one part specified as a finite set. -/
public def cutGraph (s : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := decide (u ∈ s) ≠ decide (v ∈ s)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private theorem degree_cutGraph (s : Finset (Fin n)) (v : Fin n) :
    (cutGraph s).degree v = if v ∈ s then sᶜ.card else s.card := by
  have h : (cutGraph s).neighborFinset v = if v ∈ s then sᶜ else s := by
    ext w
    rw [mem_neighborFinset]
    change (decide (v ∈ s) ≠ decide (w ∈ s)) ↔ _
    by_cases hv : v ∈ s <;> simp [hv]
  rw [← card_neighborFinset_eq_degree, h]
  split <;> rfl

private theorem edges_cutGraph (s : Finset (Fin n)) :
    (cutGraph s).edgeFinset.card = s.card * sᶜ.card := by
  have h := (cutGraph s).sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl s] at h
  simp_rw [degree_cutGraph] at h
  have h₁ : (∑ v ∈ s, if v ∈ s then sᶜ.card else s.card) = s.card * sᶜ.card := by
    calc
      _ = ∑ _v ∈ s, sᶜ.card := Finset.sum_congr rfl (fun v hv => ite_eq_left hv)
      _ = _ := by simp
  have h₂ : (∑ v ∈ sᶜ, if v ∈ s then sᶜ.card else s.card) = sᶜ.card * s.card := by
    calc
      _ = ∑ _v ∈ sᶜ, s.card := Finset.sum_congr rfl (fun v hv =>
        ite_eq_right (Finset.mem_compl.mp hv))
      _ = _ := by simp
  rw [h₁, h₂, Nat.mul_comm sᶜ.card s.card] at h
  omega

private theorem cutGraph_avoids_odd (s : Finset (Fin n)) {ℓ : ℕ}
    (hℓ : Odd ℓ) (hs : s.card ≠ sᶜ.card) : ¬ HasEqualDegreePath (cutGraph s) ℓ := by
  rintro ⟨u, v, p, _, hl, _, hd⟩
  let c : (cutGraph s).Coloring Bool := .mk (fun w => decide (w ∈ s)) (fun h => h)
  have hc := (c.odd_length_iff_not_congr p).mp (hl ▸ hℓ)
  change (¬ decide (u ∈ s) = true) ↔ decide (v ∈ s) = true at hc
  simp only [decide_eq_true_eq] at hc
  simp_rw [degree_cutGraph] at hd
  by_cases hu : u ∈ s
  · have hv : v ∉ s := fun h => hc.mpr h hu
    exact hs (by simpa [hu, hv] using hd.symm)
  · exact hs (by simpa [hu, hc.mp hu] using hd)

public theorem le_extremal_of_admissible {ℓ : ℕ} (G : SimpleGraph (Fin n))
    [dec : DecidableRel G.Adj] (hG : ¬ HasEqualDegreePath G ℓ) :
    G.edgeFinset.card ≤ extremalEqualDegreePath ℓ n := by
  have hd : dec = (fun u v => Classical.propDecidable (G.Adj u v)) := Subsingleton.elim _ _
  cases hd
  apply le_csSup (a := G.edgeFinset.card)
  · refine ⟨n.choose 2, ?_⟩
    rintro z ⟨H, _, rfl⟩
    simpa using H.card_edgeFinset_le_card_choose_two
  · exact ⟨G, hG, rfl⟩

/-- Unequal class sizes give an admissible graph at either parity of the order. -/
public theorem bipartite_lower_bound {a b ℓ : ℕ} (hne : a ≠ b) (hℓ : Odd ℓ) :
    a * b ≤ extremalEqualDegreePath ℓ (a + b) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (a + b))))
    (n := a) (by simp)
  have ht : sᶜ.card = b := by simp [Finset.card_compl, hs]
  have h := le_extremal_of_admissible (cutGraph s) (cutGraph_avoids_odd s hℓ (by simpa [hs, ht]))
  simpa [edges_cutGraph, hs, ht] using h

public theorem odd_length_lower_bound (ℓ : ℕ) (hℓ : Odd ℓ) (m : ℕ) (_hm : 1 ≤ m) :
    m ^ 2 + m ≤ extremalEqualDegreePath ℓ (2 * m + 1) := by
  have h := bipartite_lower_bound (a := m) (b := m + 1) (by omega) hℓ
  rwa [show m + (m + 1) = 2 * m + 1 by omega,
    show m * (m + 1) = m ^ 2 + m by ring] at h

end ChenMaEqualDegPath
