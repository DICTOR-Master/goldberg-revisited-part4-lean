module

public import GoldbergRevisited.FamilyTRD
public import GoldbergRevisited.Transfer  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Negative controls for the family theorems

1. **A perturbed cut (5-II-0).** The base member with the corner `D` moved from `(-1, 0, 3)` to `(-1, 0, 7/2)`
   (the top cut tilted): the four copies placed by Goldberg's motions overlap (the separation check fails) and the
   volume count fails (`26/3 ≠ 8`). `iiPerturbed.check = true` is rejected by Lean (`checks/NegControlFamilyII.lean`).
2. **A non-commuting motion (5-III).** The same six pyramids of the cube are also placed by `pyrCert`, which uses
   quarter-turns about the coordinate axes. Those matrices fail `Mot.circOK` (`pyrMots_circ_fails`), and the
   transfer genuinely breaks: for the rhombohedron `r = 3, s = 1` the conjugate `L ∘ A ∘ L⁻¹` of the quarter-turn
   `A` about the `x`-axis is not an isometry, since it sends `L w` (squared length 36) to `L (A w)` (squared length 8)
   for `w = (0, 1, 1)` (`quarterTurn_conj_not_isometry`). So the commutation hypothesis of `Cert.tiles_conj` is
   needed, and the choice of Goldberg's motions in `iiiCert` matters. `∀ k, (pyrMots k).circOK = true` is
   rejected by Lean (`checks/NegControlFamilyIII.lean`).
3. **A flat set does not fill space.** `IsTiling` requires a convex body, so a set with empty interior is never
   tiled (`not_isTiling_of_interior_empty`); for example the unit square in the plane `z = 0`
   (`flatSquare_not_fillsSpace`). Under the earlier, weaker definition (cover + disjoint interiors only, any index
   type) such a flat set was not excluded.
-/

namespace GoldbergRevisited

/-- the base member of 5-II-0 with the corner `D` moved to `(-1, 0, 7/2)` -/
def iiPerturbed : Cert :=
  { iiCert with corners := [![-1, 0, -1], ![0, 1, 0], ![1, 0, 1], ![-1, 0, 7 / 2], ![0, 1, 2]] }

/-- **negative control 1**: the perturbed copies overlap and the volume count fails -/
theorem iiPerturbed_fails : iiPerturbed.sepOK = false ∧ iiPerturbed.volOK = false ∧
    iiPerturbed.volQ = 26 / 3 ∧ iiPerturbed.delta = 8 := by decide +kernel

theorem iiPerturbed_check_fails : iiPerturbed.check = false := by decide +kernel

/-- the quarter-turn about the `x`-axis used by `pyrCert` does not commute with the circulant maps -/
theorem pyrMots_circ_fails : (pyrMots 4).circOK = false := by decide +kernel

/-- **negative control 2**: for `r = 3, s = 1` the conjugate of the quarter-turn about the `x`-axis by the circulant
map is not an isometry: `w = (0, 1, 1)` gives `‖L (A w)‖² = 8` but `‖L w‖² = 36` -/
theorem quarterTurn_conj_not_isometry :
    ‖circL 3 1 ((pyrMots 4).linR (toSp ![0, 1, 1]))‖ ^ 2 = 8 ∧ ‖circL 3 1 (toSp ![0, 1, 1])‖ ^ 2 = 36 := by
  constructor <;>
  · rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, circL_apply, Mot.linR_apply, toSp, pyrMots, aboutCentre]
    norm_num

/-- **the definition excludes degenerate pieces**: a set with empty interior is not tiled by any family of copies -/
theorem not_isTiling_of_interior_empty {ι : Type} {P : Set Space} (g : ι → Space ≃ᵃⁱ[ℝ] Space)
    (hP : interior P = ∅) : ¬ IsTiling P g := fun h => by
  have hne := h.1.2.2
  rw [hP] at hne
  exact Set.not_nonempty_empty hne

/-- the unit square in the plane `z = 0` (a flat set) -/
def flatSquare : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0]}

theorem flatSquare_interior : interior flatSquare = ∅ := by
  apply interior_eq_empty_of_null
  have hN : toSp ![0, 0, 1] ≠ 0 := toSp_ne_zero (Or.inr (Or.inr (by simp)))
  refine MeasureTheory.measure_mono_null ?_ (volume_plane hN 0)
  have hc : Convex ℝ (plane (toSp ![0, 0, 1]) 0) := by
    have e : plane (toSp ![0, 0, 1]) 0 = {z | lin ![0, 0, 1] z = 0} := by
      ext z
      simp only [plane, Set.mem_setOf_eq, lin_eq_inner]
    rw [e]
    exact convex_hyperplane (lin_isLinear _) 0
  refine convexHull_min ?_ hc
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  simp only [plane, Set.mem_setOf_eq, ← lin_eq_inner, lin]
  rcases hz with rfl | rfl | rfl | rfl <;> simp

/-- **negative control 3**: the flat unit square does not fill space -/
theorem flatSquare_not_fillsSpace : ¬ FillsSpace flatSquare := fun ⟨_, g, h⟩ =>
  not_isTiling_of_interior_empty g flatSquare_interior h

end GoldbergRevisited
