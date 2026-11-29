module

public import ChenMaEqualDegPath.Defs
import Mathlib.Tactic

open SimpleGraph

namespace ChenMaEqualDegPath

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- A common neighbor outside a prescribed forbidden set. Both endpoints belong
to that set, and neither can belong to their common neighborhood. -/
private theorem common_outside {u v : Fin n} {F : Finset (Fin n)}
    (hu : u ∈ F) (hv : v ∈ F) (hne : u ≠ v)
    (h : F.card + n < G.degree u + G.degree v + 2) :
    ∃ w ∉ F, G.Adj u w ∧ G.Adj v w := by
  let C := G.neighborFinset u ∩ G.neighborFinset v
  have hsum := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have hn : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ n := by
    simpa using Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
  have hc : G.degree u + G.degree v ≤ n + C.card := by
    change G.degree u + G.degree v ≤ n + (G.neighborFinset u ∩ G.neighborFinset v).card
    simp only [card_neighborFinset_eq_degree] at hsum
    omega
  by_contra! hbad
  have hsub : insert u (insert v C) ⊆ F := by
    intro w hw
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · exact hu
    · exact hv
    · by_contra hf
      obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hw
      exact hbad w hf (G.mem_neighborFinset _ _ |>.mp h₁) (G.mem_neighborFinset _ _ |>.mp h₂)
  have hb := Finset.card_le_card hsub
  have huc : u ∉ C := by simp [C]
  have hvc : v ∉ C := by simp [C]
  rw [Finset.card_insert_of_notMem (by simpa [hne] using huc),
    Finset.card_insert_of_notMem hvc] at hb
  omega

/-- Traverse the remaining high-degree vertices, inserting one fresh common
neighbor per step. The final two vertices are reserved before the traversal. -/
private theorem extend_anchors {D : ℕ} {x y s c : Fin n} (rest : List (Fin n))
    (p : G.Walk c x) (hp : p.IsPath) (hy : y ∉ p.support) (hs : s ∉ p.support)
    (hys : G.Adj s y) (hrest : rest.Nodup)
    (hfresh : ∀ b ∈ rest, b ∉ p.support) (hyr : y ∉ rest) (hsr : s ∉ rest)
    (hd : ∀ b ∈ c :: rest, D ≤ G.degree b)
    (hsize : n + p.length + 2 * rest.length + 1 ≤ 2 * D)
    (hend : G.Adj ((c :: rest).getLast (by simp)) s) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length = p.length + 2 * rest.length + 2 := by
  induction rest generalizing c with
  | nil =>
    change G.Adj c s at hend
    let q := (p.cons hend.symm).cons hys.symm
    have hq : q.IsPath := by
      apply (Walk.cons_isPath_iff ..).mpr
      exact ⟨(Walk.cons_isPath_iff ..).mpr ⟨hp, hs⟩, by simp [hy, hys.ne.symm]⟩
    exact ⟨q.reverse, q.isPath_reverse_iff.mpr hq, by simp [q]⟩
  | cons b tail ih =>
    let F := (p.support.toFinset ∪ (b :: tail).toFinset) ∪ {s, y}
    have hcF : c ∈ F := by simp [F]
    have hbF : b ∈ F := by simp [F]
    have hbc : b ∉ p.support := hfresh b (by simp)
    have hcb : c ≠ b := fun h => hbc (h ▸ p.start_mem_support)
    have hF : F.card ≤ p.length + 1 + (b :: tail).length + 2 := by
      have h₁ := Finset.card_union_le p.support.toFinset (b :: tail).toFinset
      have h₂ := Finset.card_union_le (p.support.toFinset ∪ (b :: tail).toFinset)
        ({s, y} : Finset (Fin n))
      have h₃ := Finset.card_insert_le s ({y} : Finset (Fin n))
      have h₄ := p.support.toFinset_card_le
      have h₅ := (b :: tail).toFinset_card_le
      simp only [Finset.card_singleton, Walk.length_support] at *
      dsimp only [F]
      omega
    have hcD := hd c (by simp)
    have hbD := hd b (by simp)
    obtain ⟨w, hw, hcw, hbw⟩ := common_outside hcF hbF hcb
      (by simp only [List.length_cons] at *; omega : F.card + n < G.degree c + G.degree b + 2)
    have hw' : w ∉ p.support ∧ w ≠ b ∧ w ∉ tail ∧ w ≠ s ∧ w ≠ y := by
      simp [F, not_or] at hw
      tauto
    let p' := (p.cons hcw.symm).cons hbw
    have hp' : p'.IsPath :=
      (Walk.cons_isPath_iff ..).mpr ⟨(Walk.cons_isPath_iff ..).mpr ⟨hp, hw'.1⟩,
        by simp [hbw.ne, hbc]⟩
    have hlen : p'.length = p.length + 2 := by simp [p']
    have hsupport (z : Fin n) : z ∈ p'.support ↔ z = b ∨ z = w ∨ z ∈ p.support := by simp [p']
    simp only [List.mem_cons, not_or] at hyr hsr
    obtain ⟨q, hq, hl⟩ := ih p' hp'
      (by simp [hsupport, hyr.1, hw'.2.2.2.2.symm, hy])
      (by simp [hsupport, hsr.1, hw'.2.2.2.1.symm, hs]) hrest.of_cons
      (fun z hz => by
        rw [hsupport]
        exact fun h => h.elim (fun e => hrest.notMem (e ▸ hz))
          (fun h => h.elim (fun e => hw'.2.2.1 (e ▸ hz))
            (hfresh z (by simp [hz]))))
      hyr.2 hsr.2 (fun z hz => hd z (List.mem_cons_of_mem _ hz))
      (by simp only [List.length_cons] at hsize; omega) hend
    exact ⟨q, hq, by simp only [List.length_cons]; omega⟩

/-- Complete a prescribed initial bridge across high vertices. A bridge of length
zero, one, or three gives the three path lengths in the paper. -/
private theorem join_ends {D t : ℕ} {x y f c : Fin n} (p : G.Walk f c)
    (rest : List (Fin n)) (hp : p.IsPath) (hrest : rest.Nodup)
    (hxy : x ≠ y) (hx : x ∉ p.support) (hy : y ∉ p.support)
    (hxr : x ∉ rest) (hyr : y ∉ rest) (hdis : ∀ b ∈ rest, b ∉ p.support)
    (hD : n + 2 * t + 2 ≤ 2 * D) (hfD : D ≤ G.degree f)
    (hd : ∀ b ∈ c :: rest, D ≤ G.degree b)
    (hDx : n + t + 4 ≤ G.degree x + D) (hDy : n + t + 4 ≤ G.degree y + D)
    (hs₁ : p.length + rest.length ≤ t + 1)
    (hs₂ : p.length + 2 * rest.length + 1 ≤ 2 * t) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length = p.length + 2 * rest.length + 4 := by
  let last := (c :: rest).getLast (by simp)
  let F := (p.support.toFinset ∪ rest.toFinset) ∪ {x, y}
  have hF (v : Fin n) : v ∈ F ↔ v ∈ p.support ∨ v ∈ rest ∨ v = x ∨ v = y := by
    simp only [F, Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hlast : last ∈ c :: rest := List.getLast_mem (by simp)
  have hl : last = c ∨ last ∈ rest := List.mem_cons.mp hlast
  have hlF : last ∈ F := (hF _).mpr (hl.elim (fun e => Or.inl (by rw [e]; exact p.end_mem_support))
    (fun h => Or.inr (Or.inl h)))
  have hyLast : y ≠ last := by
    rintro rfl
    exact hl.elim (fun e => hy (by rw [e]; exact p.end_mem_support)) hyr
  have hFcard : F.card ≤ t + 4 := by
    have h₁ := Finset.card_union_le p.support.toFinset rest.toFinset
    have h₂ := Finset.card_union_le (p.support.toFinset ∪ rest.toFinset)
      ({x, y} : Finset (Fin n))
    have h₃ := Finset.card_insert_le x ({y} : Finset (Fin n))
    have h₄ := p.support.toFinset_card_le
    have h₅ := rest.toFinset_card_le
    simp only [Finset.card_singleton, Walk.length_support] at *
    dsimp only [F]
    omega
  have hxF : x ∈ F := by simp [hF]
  have hyF : y ∈ F := by simp [hF]
  have hfF : f ∈ F := by simp [hF]
  obtain ⟨a, ha, hxa, hfa⟩ := common_outside hxF hfF (fun e => hx (e ▸ p.start_mem_support))
    (by omega : F.card + n < G.degree x + G.degree f + 2)
  have hlastD := hd _ hlast
  have hi := Finset.card_insert_le a F
  obtain ⟨s, hs, hys, hls⟩ := common_outside (Finset.mem_insert_of_mem hyF)
    (Finset.mem_insert_of_mem hlF) hyLast
    (by omega : (insert a F).card + n < G.degree y + G.degree last + 2)
  simp only [Finset.mem_insert, not_or] at hs
  rw [hF] at ha
  have hsf := hs.2
  rw [hF] at hsf
  simp only [not_or] at ha hsf
  let pp := ((p.cons hfa.symm).cons hxa).reverse
  have hpp : pp.IsPath := by
    apply (Walk.isPath_reverse_iff _).mpr
    exact (Walk.cons_isPath_iff ..).mpr ⟨(Walk.cons_isPath_iff ..).mpr ⟨hp, ha.1⟩,
      by simp [hxa.ne, hx]⟩
  have hmem (v : Fin n) : v ∈ pp.support ↔ v = x ∨ v = a ∨ v ∈ p.support := by
    simp only [pp, Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons]
  have hlen : pp.length = p.length + 2 := by simp [pp]
  obtain ⟨q, hq, hlenq⟩ := extend_anchors rest pp hpp
    (by simp [hmem, hxy.symm, Ne.symm ha.2.2.2, hy])
    (by simp [hmem, hsf.2.2.1, hs.1, hsf.1]) hys.symm hrest
    (fun b hb => by
      rw [hmem]
      exact fun h => h.elim (fun e => hxr (e ▸ hb))
        (fun h => h.elim (fun e => ha.2.1 (e ▸ hb)) (hdis b hb)))
    hyr hsf.2.1 hd (by omega) hls
  exact ⟨q, hq, by omega⟩

public theorem large_vertices_paths_a {D : ℕ} (B : Finset (Fin n)) (ht : 2 ≤ B.card)
    {x y : Fin n} (hxy : x ≠ y) (hx : x ∉ B) (hy : y ∉ B)
    (hD : n + 2 * B.card + 2 ≤ 2 * D) (hB : ∀ b ∈ B, D ≤ G.degree b)
    (hDx : n + B.card + 4 ≤ G.degree x + D) (hDy : n + B.card + 4 ≤ G.degree y + D) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length = 2 * B.card + 2 := by
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  let l := (B.erase f).toList
  have hl (z : Fin n) : z ∈ l ↔ z ≠ f ∧ z ∈ B := by simp [l]
  have hlen : l.length = B.card - 1 := by simp [l, Finset.card_erase_of_mem hf]
  have hxf : x ≠ f := fun h => hx (h ▸ hf)
  have hyf : y ≠ f := fun h => hy (h ▸ hf)
  obtain ⟨q, hq, hlenq⟩ := join_ends (D := D) (t := B.card) (.nil : G.Walk f f) l
    Walk.IsPath.nil (Finset.nodup_toList _) hxy (by simp [hxf]) (by simp [hyf])
    (by simp [hl, hx]) (by simp [hl, hy]) (fun z hz => by simpa using ((hl z).mp hz).1)
    hD (hB _ hf) (fun b hb => by rcases List.mem_cons.mp hb with rfl | h
                                 · exact hB _ hf
                                 · exact hB _ ((hl b).mp h).2)
    hDx hDy (by simp only [Walk.length_nil]; omega) (by simp only [Walk.length_nil]; omega)
  exact ⟨q, hq, by simp only [Walk.length_nil] at hlenq; omega⟩

private theorem across_bridge {D : ℕ} (B : Finset (Fin n)) {f c x y : Fin n}
    (hf : f ∈ B) (hc : c ∈ B) (hfc : f ≠ c) (p : G.Walk f c) (hp : p.IsPath)
    (hpB : ∀ z ∈ B, z ∈ p.support → z = f ∨ z = c) (hshort : p.length ≤ 3)
    (hxy : x ≠ y) (hx : x ∉ B) (hy : y ∉ B) (hxp : x ∉ p.support) (hyp : y ∉ p.support)
    (hD : n + 2 * B.card + 2 ≤ 2 * D) (hB : ∀ b ∈ B, D ≤ G.degree b)
    (hDx : n + B.card + 4 ≤ G.degree x + D) (hDy : n + B.card + 4 ≤ G.degree y + D) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length = 2 * B.card + p.length := by
  let l := ((B.erase f).erase c).toList
  have hl (z : Fin n) : z ∈ l ↔ z ≠ c ∧ z ≠ f ∧ z ∈ B := by simp [l]
  have hc' : c ∈ B.erase f := Finset.mem_erase.mpr ⟨hfc.symm, hc⟩
  have hlen : l.length + 2 = B.card := by
    have h₁ := Finset.card_erase_add_one hf
    have h₂ := Finset.card_erase_add_one hc'
    simp only [l, Finset.length_toList]
    omega
  have hd : ∀ z ∈ c :: l, D ≤ G.degree z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hB _ hc
    · exact hB _ ((hl z).mp h).2.2
  obtain ⟨q, hq, hlenq⟩ := join_ends (D := D) (t := B.card) p l hp (Finset.nodup_toList _)
    hxy hxp hyp (by simp [hl, hx]) (by simp [hl, hy])
    (fun z hz hzp => by
      obtain ⟨hzc, hzf, hzB⟩ := (hl z).mp hz
      exact (hpB z hzB hzp).elim hzf hzc)
    hD (hB _ hf) hd hDx hDy (by omega) (by omega)
  exact ⟨q, hq, by omega⟩

public theorem large_vertices_paths_b {D : ℕ} (B : Finset (Fin n)) {x y : Fin n}
    (hxy : x ≠ y) (hx : x ∉ B) (hy : y ∉ B) (hD : n + 2 * B.card + 2 ≤ 2 * D)
    (hB : ∀ b ∈ B, D ≤ G.degree b)
    (hDx : n + B.card + 4 ≤ G.degree x + D) (hDy : n + B.card + 4 ≤ G.degree y + D)
    (hedge : ∃ f ∈ B, ∃ c ∈ B, G.Adj f c) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length = 2 * B.card + 1 := by
  obtain ⟨f, hf, c, hc, hfc⟩ := hedge
  let p : G.Walk f c := .cons hfc .nil
  have hmem (z : Fin n) : z ∈ p.support ↔ z = f ∨ z = c := by simp [p]
  have avoids (z : Fin n) (hz : z ∉ B) : z ∉ p.support := fun h =>
    ((hmem z).mp h).elim (fun e => hz (e ▸ hf)) (fun e => hz (e ▸ hc))
  exact across_bridge B hf hc hfc.ne p (by simp [p, Walk.cons_isPath_iff, hfc.ne])
    (fun z _ => (hmem z).mp) (by simp [p]) hxy hx hy (avoids _ hx) (avoids _ hy)
    hD hB hDx hDy

/-- The length-three bridge uses two internal vertices outside the high set and
distinct from both endpoints. The paper's printed hypothesis omits this condition. -/
public theorem large_vertices_paths_c_of_disjoint {D : ℕ} (B : Finset (Fin n)) {x y : Fin n}
    (hxy : x ≠ y) (hx : x ∉ B) (hy : y ∉ B) (hD : n + 2 * B.card + 2 ≤ 2 * D)
    (hB : ∀ b ∈ B, D ≤ G.degree b)
    (hDx : n + B.card + 4 ≤ G.degree x + D) (hDy : n + B.card + 4 ≤ G.degree y + D)
    (hedge : ∃ f ∈ B, ∃ c ∈ B, f ≠ c ∧ ∃ a d, a ∉ B ∧ d ∉ B ∧
      x ≠ a ∧ y ≠ a ∧ x ≠ d ∧ y ≠ d ∧ G.Adj f a ∧ G.Adj a d ∧ G.Adj d c) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length = 2 * B.card + 3 := by
  obtain ⟨f, hf, c, hc, hfc, a, d, ha, hd, hxa, hya, hxd, hyd, hfa, had, hdc⟩ := hedge
  let p : G.Walk f c := .cons hfa (.cons had (.cons hdc .nil))
  have hmem (z : Fin n) : z ∈ p.support ↔ z = f ∨ z = a ∨ z = d ∨ z = c := by simp [p]
  have hfd : f ≠ d := fun e => hd (e ▸ hf)
  have hac : a ≠ c := fun e => ha (e ▸ hc)
  have hpath : p.IsPath := by
    simp [p, Walk.cons_isPath_iff, hfc, hfd, hac, hfa.ne, had.ne, hdc.ne]
  apply across_bridge B hf hc hfc p hpath _ (by simp [p]) hxy hx hy _ _ hD hB hDx hDy
  · intro z hz h
    have := (hmem z).mp h
    grind
  · rw [hmem]; grind
  · rw [hmem]; grind

/-- Lemma 2.1 with parts (a) and (b) as printed and the freshness condition
on the internal edge in part (c). Real half-order bounds are written without division. -/
public theorem large_vertices_paths {D k : ℕ} (B : Finset (Fin n))
    (ht : 2 ≤ B.card) (htk : B.card ≤ k) (hD : n + 2 * k + 2 ≤ 2 * D)
    (hB : ∀ b ∈ B, D ≤ G.degree b) {x y : Fin n}
    (hx : x ∉ B) (hy : y ∉ B) (hxy : x ≠ y)
    (hdx : n - D + B.card + 4 ≤ G.degree x) (hdy : n - D + B.card + 4 ≤ G.degree y) :
    (∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * B.card + 2) ∧
    ((∃ f ∈ B, ∃ c ∈ B, G.Adj f c) →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * B.card + 1) ∧
    ((∃ f ∈ B, ∃ c ∈ B, f ≠ c ∧ ∃ a d, a ∉ B ∧ d ∉ B ∧
      x ≠ a ∧ y ≠ a ∧ x ≠ d ∧ y ≠ d ∧ G.Adj f a ∧ G.Adj a d ∧ G.Adj d c) →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * B.card + 3) := by
  have hh : n + 2 * B.card + 2 ≤ 2 * D := by omega
  have h₁ : n + B.card + 4 ≤ G.degree x + D := by omega
  have h₂ : n + B.card + 4 ≤ G.degree y + D := by omega
  exact ⟨large_vertices_paths_a B ht hxy hx hy hh hB h₁ h₂,
    large_vertices_paths_b B hxy hx hy hh hB h₁ h₂,
    large_vertices_paths_c_of_disjoint B hxy hx hy hh hB h₁ h₂⟩

end ChenMaEqualDegPath
