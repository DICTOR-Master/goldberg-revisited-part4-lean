module

public import GoldbergRevisited.P4HexGableFam
public import GoldbergRevisited.P4HexPrisms
public import GoldbergRevisited.P4Images
public import GoldbergRevisited.P4Hex3Fam  -- lane import (scripts/chain_tail.py)

@[expose] public section

/-!
# 8-I-s and 8-I-s-0: the halves of the symmetric prisms of the first family, every member

A hexagon of the first family with a line of symmetry is, up to a scaling of the two axes, the gabled unit square of
`P4HexGableFam.lean` with either the line `v = 1/2` as its mirror (apices `(p, 1 + e)`, `(p, -e)`: case A) or the line
`u = 1/2` (apices `(1/2, 1 + e1)`, `(1/2, -e2)`: case B). The right prism of height 1 over it has a 2-fold axis: the mirror
line at mid-height. The half-turn about it maps the prism to itself and exchanges the two sides of every plane through the
axis, so each half fills space (`fillsSpace_half_frame`), and so does its image under every `diag(a, b, c)`, which gives
every right prism over every such hexagon (the half-turn stays an isometry under a scaling of the axes).
-/

namespace GoldbergRevisited

open Set

theorem isCompact_hexGableFam (p q e1 e2 : ℝ) : IsCompact (Octahedra.hexGableFam p q e1 e2) := by
  unfold Octahedra.hexGableFam; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

theorem convex_hexGableFam (p q e1 e2 : ℝ) : Convex ℝ (Octahedra.hexGableFam p q e1 e2) := convex_convexHull ℝ _

/-! ## case A -/

noncomputable def hsAM : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]]

theorem hsAM_h (z : Space) : matL hsAM (matL hsAM z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, hsAM]

/-- the half-turn about the 2-fold axis of the prism over the gabled unit square -/
noncomputable def hsA' : Space ≃ᵃ[ℝ] Space := affR hsAM hsAM hsAM_h hsAM_h !₂[0, 1, 1]

theorem hsA'_apply (z : Space) : hsA' z = !₂[z 0, 1 - z 1, 1 - z 2] := by
  ext i; fin_cases i <;> simp [hsA', affR_coord, hsAM] <;> ring

theorem hsA'_inv (z : Space) : hsA' (hsA' z) = z := by
  ext i; fin_cases i <;> simp [hsA'_apply]

theorem hsAM_ortho : OrthoR hsAM := by simp only [OrthoR, hsAM]; norm_num

/-- the half-turn about the 2-fold axis of the scaled prism -/
noncomputable def hsA (a b c : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR hsAM hsAM_ortho !₂[0, b, c]

theorem hsA_conj {a b c : ℝ} (h : a * (b * c - 0 * 0) ≠ 0) (z : Space) : hsA a b c (gE h z) = gE h (hsA' z) := by
  simp only [gE_apply, hsA'_apply]
  ext i; fin_cases i <;> simp [hsA, hsAM, isoR_coord] <;> ring

set_option maxHeartbeats 4000000 in
theorem hsA'_sub (p e : ℝ) : hsA' '' Octahedra.hexGableFam p p e e ⊆ Octahedra.hexGableFam p p e e := by
  rw [Octahedra.hexGableFam, image_hullA]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsA'_apply] <;> norm_num

theorem hsA'_P (p e : ℝ) : hsA' '' Octahedra.hexGableFam p p e e = Octahedra.hexGableFam p p e e :=
  Set.Subset.antisymm (hsA'_sub p e) (fun z hz => ⟨hsA' z, hsA'_sub p e ⟨z, hz, rfl⟩, hsA'_inv z⟩)

/-- **8-I-s and 8-I-s-0, every member (case A)**: the half of the prism by the plane through its 2-fold axis with normal `!₂[0, t, r]`, `(t, r) ≠ 0`, and its image under `diag(a, b, c)` -/
theorem hexGableHalfA (p e t r : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (he : 0 < e) (hn : ¬ (t = 0 ∧ r = 0)) {a b c : ℝ} (h : a * (b * c - 0 * 0) ≠ 0) :
    FillsSpace (gE h '' (Octahedra.hexGableFam p p e e ∩ {z | inner ℝ (!₂[0, t, r] : Space) z ≤ (t + r) / 2})) := by
  have hQ : FillsSpace ((gE h).toLinearEquiv '' Octahedra.hexGableFam p p e e) := goldberg8Ifam_image p p e e hp0 hp1 hp0 hp1 he he (gE h)
  refine fillsSpace_half_frame (gE h).toLinearEquiv hQ (isCompact_hexGableFam _ _ _ _) (convex_hexGableFam _ _ _ _) hsA' (hsA a b c)
    (fun z => hsA_conj h z) (hsA'_P p e) hsA'_inv ?_ _ ?_
  · intro h0
    apply hn
    have e0 := congrArg (fun w : Space => w 1) h0
    have e2 := congrArg (fun w : Space => w 2) h0
    simp at e0 e2
    exact ⟨e0, e2⟩
  · intro z
    simp only [inner3, hsA'_apply]
    simp
    ring

/-! ## case B -/

noncomputable def hsBM : Fin 3 → Fin 3 → ℝ := ![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]]

theorem hsBM_h (z : Space) : matL hsBM (matL hsBM z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, hsBM]

/-- the half-turn about the 2-fold axis of the prism over the gabled unit square -/
noncomputable def hsB' : Space ≃ᵃ[ℝ] Space := affR hsBM hsBM hsBM_h hsBM_h !₂[1, 0, 1]

theorem hsB'_apply (z : Space) : hsB' z = !₂[1 - z 0, z 1, 1 - z 2] := by
  ext i; fin_cases i <;> simp [hsB', affR_coord, hsBM] <;> ring

theorem hsB'_inv (z : Space) : hsB' (hsB' z) = z := by
  ext i; fin_cases i <;> simp [hsB'_apply]

theorem hsBM_ortho : OrthoR hsBM := by simp only [OrthoR, hsBM]; norm_num

/-- the half-turn about the 2-fold axis of the scaled prism -/
noncomputable def hsB (a b c : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR hsBM hsBM_ortho !₂[a, 0, c]

theorem hsB_conj {a b c : ℝ} (h : a * (b * c - 0 * 0) ≠ 0) (z : Space) : hsB a b c (gE h z) = gE h (hsB' z) := by
  simp only [gE_apply, hsB'_apply]
  ext i; fin_cases i <;> simp [hsB, hsBM, isoR_coord] <;> ring

set_option maxHeartbeats 4000000 in
theorem hsB'_sub (e1 e2 : ℝ) : hsB' '' Octahedra.hexGableFam (1 / 2) (1 / 2) e1 e2 ⊆ Octahedra.hexGableFam (1 / 2) (1 / 2) e1 e2 := by
  rw [Octahedra.hexGableFam, image_hullA]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsB'_apply] <;> norm_num

theorem hsB'_P (e1 e2 : ℝ) : hsB' '' Octahedra.hexGableFam (1 / 2) (1 / 2) e1 e2 = Octahedra.hexGableFam (1 / 2) (1 / 2) e1 e2 :=
  Set.Subset.antisymm (hsB'_sub e1 e2) (fun z hz => ⟨hsB' z, hsB'_sub e1 e2 ⟨z, hz, rfl⟩, hsB'_inv z⟩)

/-- **8-I-s and 8-I-s-0, every member (case B)**: the half of the prism by the plane through its 2-fold axis with normal `!₂[t, 0, r]`, `(t, r) ≠ 0`, and its image under `diag(a, b, c)` -/
theorem hexGableHalfB (e1 e2 t r : ℝ) (he1 : 0 < e1) (he2 : 0 < e2) (hn : ¬ (t = 0 ∧ r = 0)) {a b c : ℝ} (h : a * (b * c - 0 * 0) ≠ 0) :
    FillsSpace (gE h '' (Octahedra.hexGableFam (1 / 2) (1 / 2) e1 e2 ∩ {z | inner ℝ (!₂[t, 0, r] : Space) z ≤ (t + r) / 2})) := by
  have hQ : FillsSpace ((gE h).toLinearEquiv '' Octahedra.hexGableFam (1 / 2) (1 / 2) e1 e2) := goldberg8Ifam_image (1 / 2) (1 / 2) e1 e2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) he1 he2 (gE h)
  refine fillsSpace_half_frame (gE h).toLinearEquiv hQ (isCompact_hexGableFam _ _ _ _) (convex_hexGableFam _ _ _ _) hsB' (hsB a b c)
    (fun z => hsB_conj h z) (hsB'_P e1 e2) hsB'_inv ?_ _ ?_
  · intro h0
    apply hn
    have e0 := congrArg (fun w : Space => w 0) h0
    have e2 := congrArg (fun w : Space => w 2) h0
    simp at e0 e2
    exact ⟨e0, e2⟩
  · intro z
    simp only [inner3, hsB'_apply]
    simp
    ring

end GoldbergRevisited
