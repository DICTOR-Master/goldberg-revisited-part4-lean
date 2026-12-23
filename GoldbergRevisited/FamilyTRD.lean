module

public import GoldbergRevisited.FamilyIII
public import GoldbergRevisited.CubePyramid  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# The TRD trapezoid pyramid is the member of 5-II-0 with rhombus angle 120 degrees

The trapezoid pyramid of the trapezo-rhombic dodecahedron (TRD) study (half of its shape (c) by the mirror plane
through `A, F, G`) has corners `A (0, 0, 0)`, `B (1, -2, -1)`, `C (1, -2, 1)`, `F (2, -1, -2)`, `G (2, -1, 2)` in a
frame with Gram matrix `e₁·e₁ = e₂·e₂ = 1/9`, `e₁·e₂ = 1/18`, `e₃·e₃ = 1/24`, `e₃ ⟂ e₁, e₂`. In Euclidean
coordinates we take `e₁ = (1/3, 0, 0)`, `e₂ = (1/6, √3/6, 0)`, `e₃ = (0, 0, √6/12)` (this Gram matrix), so the corners
are `A (0, 0, 0)`, `B (0, -√3/3, -√6/12)`, `C (0, -√3/3, √6/12)`, `F (1/2, -√3/6, -√6/6)`, `G (1/2, -√3/6, √6/6)`.

It is the image of `goldberg5II0 (√3/6) (1/2) (√2/2)` (`q / p = √3`: rhombus angle `2 arctan √3 = 120°`; slope
`s = √2/2`) under the rotation by 150 degrees about the `z`-axis followed by a translation; corners
`A ↦ F`, `B ↦ B`, `C ↦ A`, `D ↦ G`, `E ↦ C` (the vertex map of finding 13 of the study).
-/

namespace GoldbergRevisited

open Set

/-- the rotation by 150 degrees about the `z`-axis -/
noncomputable def rot150L : Space →ₗ[ℝ] Space where
  toFun z := WithLp.toLp 2 ![-(√3 / 2) * z 0 - 1 / 2 * z 1, 1 / 2 * z 0 - (√3 / 2) * z 1, z 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

theorem rot150L_apply (z : Space) :
    rot150L z = !₂[-(√3 / 2) * z 0 - 1 / 2 * z 1, 1 / 2 * z 0 - (√3 / 2) * z 1, z 2] := rfl

theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem norm_rot150L (z : Space) : ‖rot150L z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rot150L_apply]
  simp
  linear_combination (z 0 ^ 2 + z 1 ^ 2) / 4 * sqrt3_sq

/-- the rotation followed by the translation by `(1/4, -√3/12, -√6/12)`, as an isometry -/
noncomputable def trdIso : Space ≃ᵃⁱ[ℝ] Space :=
  (LinearIsometry.toLinearIsometryEquiv ⟨rot150L, norm_rot150L⟩ rfl).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ Space !₂[1 / 4, -(√3 / 12), -(√6 / 12)])

theorem trdIso_apply (z : Space) : trdIso z = !₂[1 / 4, -(√3 / 12), -(√6 / 12)] + rot150L z := rfl

theorem sqrt6_eq : √6 = √2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

/-- the TRD trapezoid pyramid is congruent to the 5-II-0 member with rhombus angle 120 degrees -/
theorem trdIso_image : trdIso '' goldberg5II0 (√3 / 6) (1 / 2) (√2 / 2) = trdTrapezoidPyramid := by
  rw [goldberg5II0, image_hull, trdTrapezoidPyramid]
  have h3 := sqrt3_sq
  have h6 := sqrt6_eq
  have eA : trdIso !₂[-(√3 / 6), 0, -(√2 / 2 * (√3 / 6))] = !₂[1 / 2, -(√3 / 6), -(√6 / 6)] := by
    rw [trdIso_apply, rot150L_apply]; ext i; fin_cases i <;> simp [h6] <;> linarith
  have eB : trdIso !₂[0, 1 / 2, 0] = !₂[0, -(√3 / 3), -(√6 / 12)] := by
    rw [trdIso_apply, rot150L_apply]; ext i; fin_cases i <;> simp [h6] <;> linarith
  have eC : trdIso !₂[√3 / 6, 0, √2 / 2 * (√3 / 6)] = !₂[0, 0, 0] := by
    rw [trdIso_apply, rot150L_apply]; ext i; fin_cases i <;> simp [h6] <;> linarith
  have eD : trdIso !₂[-(√3 / 6), 0, 3 * (√2 / 2 * (√3 / 6))] = !₂[1 / 2, -(√3 / 6), √6 / 6] := by
    rw [trdIso_apply, rot150L_apply]; ext i; fin_cases i <;> simp [h6] <;> linarith
  have eE : trdIso !₂[0, 1 / 2, 2 * (√2 / 2 * (√3 / 6))] = !₂[0, -(√3 / 3), √6 / 12] := by
    rw [trdIso_apply, rot150L_apply]; ext i; fin_cases i <;> simp [h6] <;> linarith
  simp only [image_insert_eq, image_singleton, eA, eB, eC, eD, eE]
  congr 1
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- **the TRD trapezoid pyramid (Goldberg's 5-II-0 at rhombus angle 120°) tiles space** -/
theorem trd_member_fillsSpace : FillsSpace (goldberg5II0 (√3 / 6) (1 / 2) (√2 / 2)) :=
  iiFamily_fillsSpace _ _ _ (by positivity) (by norm_num) (by positivity)

theorem trd_fillsSpace : FillsSpace trdTrapezoidPyramid :=
  trdIso_image ▸ fillsSpace_image trdIso trd_member_fillsSpace

end GoldbergRevisited
