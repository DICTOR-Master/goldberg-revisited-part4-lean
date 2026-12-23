module

public import GoldbergRevisited.HexaClam
public import GoldbergRevisited.HexaHouse
public import GoldbergRevisited.HexaCube  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-XIX (half of an isosceles triangular prism): every member fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §4 and table p. 102, 6-XIX: the prism `Q` with
lateral vector `(dx, 0, L)` over the isosceles triangle `B₁ (-w, 0, 0)`, `B₂ (w, 0, 0)`, `B₃ (0, c, 0)` (a prism with
parallel ends: it fills space, Part I's `tp_prism_fillsSpace`) is cut by the plane through its axis `x = dx/2`,
`z = L/2` that meets the ends at `x = -e` and `x = dx + e` (`0 < e < w`): `f(z) = -L x + (dx + 2e) z = L e`. The
half-turn about the axis, `(x, y, z) ↦ (dx - x, y, L - z)`, maps `Q` to itself and reverses `f` about `L e`
(`fillsSpace_half`). Of the nine crossing points of the clipping lemma, seven are corners of the piece or the
midpoint `(dx/2, 0, L/2)` of two corners, and two lie on the segments from `(dx/2, c, L/2)` to the corners at height
`c (w - e)/w` (weights `w/(w + 2e)`, `2e/(w + 2e)`).
-/

namespace GoldbergRevisited

open Set

/-- **every member of Goldberg's 6-XIX fills space** (`w, c, L > 0`, `0 < e < w`, `dx` any) -/
theorem goldberg6XIX_fillsSpace {w c L dx e : ℝ} (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) (he : 0 < e)
    (hew : e < w) : FillsSpace (goldberg6XIX w c L dx e) := by
  have hw' : w ≠ 0 := hw.ne'
  have hwe : 0 < w + 2 * e := by linarith
  set σ := isoR halfTurnY halfTurnY_ortho (dL L dx)
  set N : Space := !₂[-L, 0, dx + 2 * e]
  set B₁ : Space := !₂[-w, 0, 0]
  set B₂ : Space := !₂[w, 0, 0]
  set B₃ : Space := !₂[0, c, 0]
  set T₁ : Space := !₂[dx - w, 0, L]
  set T₂ : Space := !₂[dx + w, 0, L]
  set T₃ : Space := !₂[dx, c, L]
  set V₁ : Space := !₂[-e, 0, 0]
  set V₂ : Space := !₂[dx + e, 0, L]
  set V₃ : Space := !₂[dx + e, c * (w - e) / w, L]
  set V₄ : Space := !₂[-e, c * (w - e) / w, 0]
  set V₅ : Space := !₂[dx / 2, c, L / 2]
  set M : Space := !₂[dx / 2, 0, L / 2]
  set O : Fin 3 → Space := ![B₁, B₂, B₃]
  have hf := isLinearMap_inner N
  have fz : ∀ z : Space, inner ℝ N z = -L * z 0 + (dx + 2 * e) * z 2 := by intro z; rw [inner3]; simp [N]
  have hQ : tp O (dL L dx) (fun _ => 0) (fun i => (fun _ => (0 : ℝ)) i + 1) =
      convexHull ℝ ({B₂, B₃, T₂} ∪ {B₁, T₁, T₃}) := by
    apply tp_eq_hull
    intro z
    have c0 : O 0 + (0 : ℝ) • dL L dx = B₁ := by simp [O]
    have c1 : O 1 + (0 : ℝ) • dL L dx = B₂ := by simp [O]
    have c2 : O 2 + (0 : ℝ) • dL L dx = B₃ := by simp [O]
    have c3 : O 0 + (0 + 1 : ℝ) • dL L dx = T₁ := by ext j; fin_cases j <;> simp [O, B₁, T₁, dL] <;> ring
    have c4 : O 1 + (0 + 1 : ℝ) • dL L dx = T₂ := by ext j; fin_cases j <;> simp [O, B₂, T₂, dL] <;> ring
    have c5 : O 2 + (0 + 1 : ℝ) • dL L dx = T₃ := by ext j; fin_cases j <;> simp [O, B₃, T₃, dL]
    simp only [c0, c1, c2, c3, c4, c5]
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  have hQf : FillsSpace (convexHull ℝ ({B₂, B₃, T₂} ∪ {B₁, T₁, T₃})) := by
    rw [← hQ]
    refine tp_prism_fillsSpace O (dL L dx) ?_ (fun _ => 0) (T := 1) one_ne_zero
    have : rdet (O 1 - O 0) (O 2 - O 0) (dL L dx) = 2 * w * c * L := by simp [rdet, O, B₁, B₂, B₃, dL]; ring
    rw [this]; positivity
  have hP : goldberg6XIX w c L dx e = convexHull ℝ {B₂, T₂, V₁, V₂, B₃, V₅, V₃, V₄} := rfl
  have hQv : Convex ℝ (convexHull ℝ ({B₂, B₃, T₂} ∪ {B₁, T₁, T₃})) := convex_convexHull ℝ _
  have hPv : Convex ℝ (goldberg6XIX w c L dx e) := convex_convexHull ℝ _
  have qm : ∀ v ∈ ({B₂, B₃, T₂, B₁, T₁, T₃} : Set Space), v ∈ convexHull ℝ ({B₂, B₃, T₂} ∪ {B₁, T₁, T₃}) := by
    intro v hv; apply subset_convexHull; simp only [mem_insert_iff, mem_singleton_iff] at hv
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have pm : ∀ v ∈ ({B₂, T₂, V₁, V₂, B₃, V₅, V₃, V₄} : Set Space), v ∈ goldberg6XIX w c L dx e := fun v hv =>
    subset_convexHull ℝ _ hv
  have fB₁ : inner ℝ N B₁ = L * w := by rw [fz]; simp [B₁]
  have fB₂ : inner ℝ N B₂ = -(L * w) := by rw [fz]; simp [B₂]
  have fB₃ : inner ℝ N B₃ = 0 := by rw [fz]; simp [B₃]
  have fT₁ : inner ℝ N T₁ = L * w + 2 * (L * e) := by rw [fz]; simp [T₁]; ring
  have fT₂ : inner ℝ N T₂ = 2 * (L * e) - L * w := by rw [fz]; simp [T₂]; ring
  have fT₃ : inner ℝ N T₃ = 2 * (L * e) := by rw [fz]; simp [T₃]; ring
  have fV₁ : inner ℝ N V₁ = L * e := by rw [fz]; simp [V₁]
  have fV₂ : inner ℝ N V₂ = L * e := by rw [fz]; simp [V₂]; ring
  have fV₃ : inner ℝ N V₃ = L * e := by rw [fz]; simp [V₃]; ring
  have fV₄ : inner ℝ N V₄ = L * e := by rw [fz]; simp [V₄]
  have fV₅ : inner ℝ N V₅ = L * e := by rw [fz]; simp [V₅]; ring
  have fM : inner ℝ N M = L * e := by rw [fz]; simp [M]; ring
  have hLe : 0 < L * e := mul_pos hL he
  have hLw : L * e < L * w := mul_lt_mul_of_pos_left hew hL
  refine fillsSpace_half hQf (by rw [hP]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) hPv σ (N := N)
    (by intro h; have := congrArg (fun z : Space => z 0) h; simp [N] at this; linarith) (L * e) ?_ ?_ ?_ ?_ ?_ ?_
  · -- the piece lies in the prism
    rw [hP]
    refine convexHull_min ?_ hQv
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact qm _ (by simp)
    · exact qm _ (by simp)
    · have := hQv (qm B₂ (by simp)) (qm B₁ (by simp))
        (by have : 0 ≤ w - e := by linarith
            positivity : (0 : ℝ) ≤ (w - e) / (2 * w)) (by positivity : (0 : ℝ) ≤ (w + e) / (2 * w))
        (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [V₁, B₂, B₁] <;> field_simp <;> ring
    · have := hQv (qm T₂ (by simp)) (qm T₁ (by simp)) (by positivity : (0 : ℝ) ≤ (w + e) / (2 * w))
        (by have : 0 ≤ w - e := by linarith
            positivity : (0 : ℝ) ≤ (w - e) / (2 * w)) (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [V₂, T₂, T₁] <;> field_simp <;> ring
    · exact qm _ (by simp)
    · have := hQv (qm B₃ (by simp)) (qm T₃ (by simp)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [V₅, B₃, T₃] <;> ring
    · have := hQv (qm T₂ (by simp)) (qm T₃ (by simp)) (by positivity : (0 : ℝ) ≤ e / w)
        (by have : 0 ≤ w - e := by linarith
            positivity : (0 : ℝ) ≤ (w - e) / w) (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [V₃, T₂, T₃] <;> field_simp <;> ring
    · have := hQv (qm B₃ (by simp)) (qm B₁ (by simp)) (by
            have : 0 ≤ w - e := by linarith
            positivity : (0 : ℝ) ≤ (w - e) / w) (by positivity : (0 : ℝ) ≤ e / w) (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [V₄, B₃, B₁] <;> field_simp <;> ring
  · -- the half-turn maps the prism to itself
    rw [image_hull]
    congr 1
    simp only [image_union, image_insert_eq, image_singleton]
    have e1 : σ B₁ = T₂ := by ext j; fin_cases j <;> simp [σ, isoR_coord, halfTurnY, B₁, T₂, dL]
    have e2 : σ B₂ = T₁ := by ext j; fin_cases j <;> simp [σ, isoR_coord, halfTurnY, B₂, T₁, dL] <;> ring
    have e3 : σ B₃ = T₃ := by ext j; fin_cases j <;> simp [σ, isoR_coord, halfTurnY, B₃, T₃, dL]
    have e4 : σ T₁ = B₂ := by ext j; fin_cases j <;> simp [σ, isoR_coord, halfTurnY, B₂, T₁, dL]
    have e5 : σ T₂ = B₁ := by ext j; fin_cases j <;> simp [σ, isoR_coord, halfTurnY, B₁, T₂, dL] <;> ring
    have e6 : σ T₃ = B₃ := by ext j; fin_cases j <;> simp [σ, isoR_coord, halfTurnY, B₃, T₃, dL]
    rw [e1, e2, e3, e4, e5, e6]
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  · intro z; ext j; fin_cases j <;> simp [σ, isoR_coord, halfTurnY, dL]
  · intro z; rw [fz, fz]; simp [σ, isoR_coord, halfTurnY, dL]; ring
  · -- the piece lies in the half `f ≤ L e`
    intro z hz
    rw [hP] at hz
    refine hull_inner_le ?_ z hz
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fB₂]; linarith
    · rw [fT₂]; linarith
    · rw [fV₁]
    · rw [fV₂]
    · rw [fB₃]; linarith
    · rw [fV₅]
    · rw [fV₃]
    · rw [fV₄]
  · -- the clipping lemma
    have pM : M ∈ goldberg6XIX w c L dx e := by
      have := hPv (pm V₁ (by simp)) (pm V₂ (by simp)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [M, V₁, V₂] <;> ring
    have pX : ∀ {V : Space}, V ∈ goldberg6XIX w c L dx e →
        (w / (w + 2 * e)) • V + (2 * e / (w + 2 * e)) • V₅ ∈ goldberg6XIX w c L dx e := fun hV =>
      hPv hV (pm V₅ (by simp)) (by positivity) (by positivity) (by field_simp)
    refine clip_subset hf hPv ?_ ?_ ?_
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨pm _ (by simp), by rw [fB₂]; linarith⟩
      · exact ⟨pm _ (by simp), by rw [fB₃]; linarith⟩
      · exact ⟨pm _ (by simp), by rw [fT₂]; linarith⟩
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · rw [fB₁]; linarith
      · rw [fT₁]; linarith
      · rw [fT₃]; linarith
    · intro s hs u hu
      simp only [mem_insert_iff, mem_singleton_iff] at hs hu
      rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
      · rw [cross_eq_of hf (by rw [fB₂, fB₁]; linarith) ((w + e) / (2 * w))
          (by ext j; fin_cases j <;> simp [V₁, B₂, B₁] <;> field_simp <;> ring) fV₁]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fB₂, fT₁]; linarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [M, B₂, T₁] <;> ring) fM]
        exact pM
      · rw [cross_eq_of hf (s := B₂) (t := T₃) (y := (w / (w + 2 * e)) • V₃ + (2 * e / (w + 2 * e)) • V₅) (by rw [fB₂, fT₃]; linarith)
          ((w + e) / (w + 2 * e))
          (show (w / (w + 2 * e)) • V₃ + (2 * e / (w + 2 * e)) • V₅ = B₂ + ((w + e) / (w + 2 * e)) • (T₃ - B₂) by
            ext j; fin_cases j <;> simp [V₃, V₅, B₂, T₃] <;> field_simp <;> ring)
          (by rw [fz]; simp [V₃, V₅]; field_simp; ring)]
        exact pX (pm _ (by simp))
      · rw [cross_eq_of hf (by rw [fB₃, fB₁]; positivity) (e / w)
          (by ext j; fin_cases j <;> simp [V₄, B₃, B₁] <;> field_simp <;> ring) fV₄]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (s := B₃) (t := T₁) (y := (w / (w + 2 * e)) • V₄ + (2 * e / (w + 2 * e)) • V₅) (by rw [fB₃, fT₁]; positivity)
          (e / (w + 2 * e))
          (show (w / (w + 2 * e)) • V₄ + (2 * e / (w + 2 * e)) • V₅ = B₃ + (e / (w + 2 * e)) • (T₁ - B₃) by
            ext j; fin_cases j <;> simp [V₄, V₅, B₃, T₁] <;> field_simp <;> ring)
          (by rw [fz]; simp [V₄, V₅]; field_simp; ring)]
        exact pX (pm _ (by simp))
      · rw [cross_eq_of hf (by rw [fB₃, fT₃]; positivity) (1 / 2)
          (by ext j; fin_cases j <;> simp [V₅, B₃, T₃] <;> ring) fV₅]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fT₂, fB₁]; linarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [M, T₂, B₁] <;> ring) fM]
        exact pM
      · rw [cross_eq_of hf (by rw [fT₂, fT₁]; linarith) ((w - e) / (2 * w))
          (by ext j; fin_cases j <;> simp [V₂, T₂, T₁] <;> field_simp <;> ring) fV₂]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fT₂, fT₃]; linarith) ((w - e) / w)
          (by ext j; fin_cases j <;> simp [V₃, T₂, T₃] <;> field_simp <;> ring) fV₃]
        exact pm _ (by simp)

end GoldbergRevisited
