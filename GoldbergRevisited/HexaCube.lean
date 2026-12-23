module

public import GoldbergRevisited.HexaClam
public import GoldbergRevisited.FamilyIII
public import GoldbergRevisited.PentaColumns  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Pieces of the unit cube cut about its 3-fold axis; Goldberg's 6-X: every member fills space

* `cube_cells_tiling`: copies `g k '' P` lying in the unit cube `[0, 1]³`, meeting pairwise in null sets, of total
  volume at least 1, followed by the translations of `ℤ³`, tile space (`tiling_of_cells`; two cubes `x` apart,
  `x ≠ 0`, are separated by a coordinate plane).
* The cyclic permutations of the coordinates (`cycR j`, rotations about `x = y = z`) commute with the circulant maps
  (`cycR_circL`), so a tiling of the cube frame by them and by `ℤ³` is carried to every trigonal rhombohedron
  (`tiles_map`).
* 6-X (M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977), table p. 101 and p. 104): in the cube
  frame the piece is `P k = hull {0, (0, 1, 0), (1, 1, 0), (1, k, 0), (1, 1, 1), (0, 1, k)}`, `k = (2a + 1)/(a + 2)`,
  `0 < k < 1`; its three rotations lie in the three sectors (separated by the planes through the axis and `(1, k, 0)`
  or its rotations), and it contains the tetrahedra `F O X B`, `F O B A`, `F O A Y` of volumes `(1 - k)/6`, `1/6`,
  `k/6`: total `1/3`. The volume route then gives the tiling; the circulant map gives every member.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-- the standard basis -/
noncomputable def unitB : Fin 3 → Space := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]

/-- the unit cube as a set of coordinates -/
def unitBox : Set Space := {z | ∀ i, 0 ≤ z i ∧ z i ≤ 1}

theorem inner_unitB (i : Fin 3) (z : Space) : inner ℝ (unitB i) z = z i := by
  fin_cases i <;> simp [unitB, inner3]

theorem latR_unitB_coord (x : Fin 3 → ℤ) (i : Fin 3) : latR unitB x i = x i := by
  fin_cases i <;> simp [latR, unitB, Fin.sum_univ_three]

theorem unitBox_slab {K : Set Space} (hK : K ⊆ unitBox) (i : Fin 3) : K ⊆ slab (unitB i) (1 / 2) := by
  intro z hz
  rw [mem_slab, inner_unitB, abs_le]
  have := hK hz i
  constructor <;> linarith [this.1, this.2]

/-- two sets in the unit cube, the second moved by a non-zero integer vector, meet in a null set -/
theorem unitBox_null {K K' : Set Space} (hK : K ⊆ unitBox) (hK' : K' ⊆ unitBox) {x : Fin 3 → ℤ} (hx : x ≠ 0) :
    volume (K ∩ (latR unitB x +ᵥ K')) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  have hN : unitB i ≠ 0 := by
    intro h0; have := congrArg (fun z : Space => z i) h0
    fin_cases i <;> simp [unitB] at this
  apply gap_null hN (unitBox_slab hK i) (unitBox_slab hK' i)
  rw [inner_unitB, latR_unitB_coord]
  exact int_abs_ge_one hi

/-- **cells in the unit cube with total volume 1 tile space with `ℤ³`** -/
theorem cube_cells_tiling {ι : Type} [Fintype ι] {P : Set Space} (hPc : IsCompact P) (hPv : Convex ℝ P)
    (g : ι → Space ≃ᵃⁱ[ℝ] Space) (hbox : ∀ k, g k '' P ⊆ unitBox)
    (hnull : ∀ k k', k ≠ k' → volume (g k '' P ∩ g k' '' P) = 0)
    (hvol : ENNReal.ofReal 1 ≤ ∑ k, volume (g k '' P)) :
    IsTiling P (fun p : ι × (Fin 3 → ℤ) => (g p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR unitB p.2))) := by
  have hdet : rdet (unitB 0) (unitB 1) (unitB 2) = 1 := by simp [unitB, rdet]
  refine tiling_of_cells (by rw [hdet]; norm_num) hPc hPv g ?_ (by rw [hdet, abs_one]; exact hvol)
  intro k k' x hne
  by_cases hx : x = 0
  · subst hx
    rw [latR_zero, zero_vadd]
    exact hnull k k' (fun h => hne ⟨h, rfl⟩)
  · exact unitBox_null (hbox k) (hbox k') hx

/-- the rotations about `x = y = z`: the identity, `(x, y, z) ↦ (z, x, y)`, `(x, y, z) ↦ (y, z, x)` -/
def cycM : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]]

theorem cycM_ortho (j : Fin 3) : OrthoR (cycM j) := by
  fin_cases j <;> simp [OrthoR, cycM]

noncomputable def cycR (j : Fin 3) : Space ≃ᵃⁱ[ℝ] Space := isoR (cycM j) (cycM_ortho j) 0

theorem cycR_circL (j : Fin 3) (r s : ℝ) (z : Space) : cycR j (circL r s z) = circL r s (cycR j z) := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [cycR, isoR_coord, cycM, circL_apply] <;> ring_nf <;> simp

/-- a tiling of the cube frame by rotations about the axis and `ℤ³` is carried to every trigonal rhombohedron -/
theorem circ_transfer {ι : Type} (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) {P : Set Space}
    (c : ι → Fin 3) (ht : IsTiling P (fun p : ι × (Fin 3 → ℤ) =>
      (cycR (c p.1)).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR unitB p.2)))) :
    FillsSpace (circE r s h1 h2 '' P) := by
  refine ⟨_, _, tiles_map (circE r s h1 h2) (h := fun p : ι × (Fin 3 → ℤ) =>
    (cycR (c p.1)).trans (AffineIsometryEquiv.constVAdd ℝ Space (circE r s h1 h2 (latR unitB p.2)))) ?_ ht⟩
  intro p z
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add,
    map_add, circE_apply]
  rw [cycR_circL]

/-- two hulls on the two sides of a plane meet in a null set -/
theorem hull_null {S S' : Set Space} {N : Space} (hN : N ≠ 0) {c : ℝ} (h : ∀ v ∈ S, inner ℝ N v ≤ c)
    (h' : ∀ v ∈ S', c ≤ inner ℝ N v) : volume (convexHull ℝ S ∩ convexHull ℝ S') = 0 :=
  null_of_sides hN (fun z hz => hull_inner_le h z hz) (fun z hz => hull_inner_ge h' z hz)

theorem convex_unitBox : Convex ℝ unitBox := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 := hx i; have h2 := hy i
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem hull_sub_unitBox {S : Set Space} (h : ∀ v ∈ S, ∀ i, 0 ≤ v i ∧ v i ≤ 1) : convexHull ℝ S ⊆ unitBox :=
  convexHull_min h convex_unitBox

/-! ## 6-X in the cube frame -/

/-- the piece of 6-X in the cube frame -/
def cubeX (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0], !₂[1, k, 0], !₂[1, 1, 1], !₂[0, 1, k]}

section CubeX

variable {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
include hk0 hk1

theorem cubeX_box (j : Fin 3) : cycR j '' cubeX k ⊆ unitBox := by
  rw [cubeX, image_hull]
  apply hull_sub_unitBox
  rintro _ ⟨v, hv, rfl⟩ i
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> fin_cases i <;>
    simp [cycR, isoR_coord, cycM] <;> constructor <;> linarith

theorem cubeX_null {j j' : Fin 3} (h : j ≠ j') : volume (cycR j '' cubeX k ∩ cycR j' '' cubeX k) = 0 := by
  have n0 : (!₂[-k, 1, k - 1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 1) h; simp at this
  have n1 : (!₂[k - 1, -k, 1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 2) h; simp at this
  have n2 : (!₂[1, k - 1, -k] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  have m0 : (!₂[k, -1, 1 - k] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 1) h; simp at this
  have m1 : (!₂[1 - k, k, -1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 2) h; simp at this
  have m2 : (!₂[-1, 1 - k, k] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  rw [cubeX, image_hull, image_hull]
  fin_cases j <;> fin_cases j'
  · exact absurd rfl h
  · refine hull_null n1 (c := 0) ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cycR, isoR_coord, cycM, inner3] <;> nlinarith
  · refine hull_null m0 (c := 0) ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cycR, isoR_coord, cycM, inner3] <;> nlinarith
  · refine hull_null m1 (c := 0) ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cycR, isoR_coord, cycM, inner3] <;> nlinarith
  · exact absurd rfl h
  · refine hull_null n2 (c := 0) ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cycR, isoR_coord, cycM, inner3] <;> nlinarith
  · refine hull_null n0 (c := 0) ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cycR, isoR_coord, cycM, inner3] <;> nlinarith
  · refine hull_null m2 (c := 0) ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cycR, isoR_coord, cycM, inner3] <;> nlinarith
  · exact absurd rfl h

omit hk0 hk1 in
theorem tet_sub {S : Set Space} (hS : Convex ℝ S) {a b c d : Space} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) : convexHull ℝ {a, b, c, d} ⊆ S := by
  apply convexHull_min _ hS
  intro v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [ha, hb, hc, hd]

omit hk0 hk1 in
theorem tet_nullmeas (a b c d : Space) : NullMeasurableSet (convexHull ℝ {a, b, c, d}) volume :=
  ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet.nullMeasurableSet

theorem volume_cubeX : ENNReal.ofReal (1 / 3) ≤ volume (cubeX k) := by
  set O : Space := !₂[0, 0, 0]; set A : Space := !₂[0, 1, 0]; set B : Space := !₂[1, 1, 0]
  set X : Space := !₂[1, k, 0]; set F : Space := !₂[1, 1, 1]; set Y : Space := !₂[0, 1, k]
  have hc : Convex ℝ (cubeX k) := convex_convexHull ℝ _
  have m : ∀ v ∈ ({O, A, B, X, F, Y} : Set Space), v ∈ cubeX k := fun v hv => subset_convexHull ℝ _ hv
  have hsub : convexHull ℝ {O, X, B, F} ∪ convexHull ℝ {O, B, A, F} ∪ convexHull ℝ {O, A, Y, F} ⊆ cubeX k :=
    union_subset (union_subset (tet_sub hc (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) (m _ (by simp)))
      (tet_sub hc (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) (m _ (by simp))))
      (tet_sub hc (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) (m _ (by simp)))
  have nxy : (!₂[1, -1, 0] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  have nxz : (!₂[1, 0, -1] : Space) ≠ 0 := by intro h; have := congrArg (fun z : Space => z 0) h; simp at this
  have n12 : volume (convexHull ℝ {O, B, A, F} ∩ convexHull ℝ {O, X, B, F}) = 0 := by
    refine hull_null nxy (c := 0) ?_ ?_ <;> intro v hv <;> simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl <;> simp [O, A, B, X, F, inner3] <;> linarith
  have n13 : volume (convexHull ℝ {O, A, Y, F} ∩ convexHull ℝ {O, X, B, F}) = 0 := by
    refine hull_null nxz (c := 0) ?_ ?_ <;> intro v hv <;> simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl <;> simp [O, A, B, X, F, Y, inner3] <;> linarith
  have n23 : volume (convexHull ℝ {O, A, Y, F} ∩ convexHull ℝ {O, B, A, F}) = 0 := by
    refine hull_null nxz (c := 0) ?_ ?_ <;> intro v hv <;> simp only [mem_insert_iff, mem_singleton_iff] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl <;> simp [O, A, B, F, Y, inner3] <;> linarith
  have hU : volume (convexHull ℝ {O, X, B, F} ∪ convexHull ℝ {O, B, A, F} ∪ convexHull ℝ {O, A, Y, F}) =
      volume (convexHull ℝ {O, X, B, F}) + volume (convexHull ℝ {O, B, A, F}) +
        volume (convexHull ℝ {O, A, Y, F}) := by
    rw [measure_union₀ (tet_nullmeas _ _ _ _), measure_union₀ (tet_nullmeas _ _ _ _)]
    · rw [AEDisjoint, inter_comm]; exact n12
    · rw [AEDisjoint, union_inter_distrib_right, inter_comm, inter_comm (convexHull ℝ {O, B, A, F})]
      exact measure_union_null n13 n23
  have v1 := volume_tet_ge O X B F
  have v2 := volume_tet_ge O B A F
  have v3 := volume_tet_ge O A Y F
  rw [show |rdet (X - O) (B - X) (F - B)| / 6 = (1 - k) / 6 by
    rw [show rdet (X - O) (B - X) (F - B) = 1 - k by simp [O, X, B, F, rdet], abs_of_nonneg (by linarith)]] at v1
  rw [show |rdet (B - O) (A - B) (F - A)| / 6 = 1 / 6 by
    rw [show rdet (B - O) (A - B) (F - A) = 1 by simp [O, A, B, F, rdet]]; norm_num] at v2
  rw [show |rdet (A - O) (Y - A) (F - Y)| / 6 = k / 6 by
    rw [show rdet (A - O) (Y - A) (F - Y) = k by simp [O, A, Y, F, rdet], abs_of_nonneg hk0]] at v3
  refine le_trans ?_ (measure_mono hsub)
  rw [hU, show (1 / 3 : ℝ) = (1 - k) / 6 + 1 / 6 + k / 6 by ring,
    ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_add (by linarith) (by norm_num)]
  gcongr

/-- **the cube-frame piece of 6-X tiles space with its two rotations and `ℤ³`** -/
theorem cubeX_tiling : IsTiling (cubeX k) (fun p : Fin 3 × (Fin 3 → ℤ) =>
    (cycR p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR unitB p.2))) := by
  refine cube_cells_tiling (P := cubeX k) (by unfold cubeX; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ _) cycR (cubeX_box hk0 hk1) (fun j j' h => cubeX_null hk0 hk1 h) ?_
  have hv : ∀ j, volume (cycR j '' cubeX k) = volume (cubeX k) := fun j => volume_isometry_image _ _
  rw [Finset.sum_congr rfl (fun j _ => hv j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  calc ENNReal.ofReal 1 = (3 : ℕ) • ENNReal.ofReal (1 / 3) := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ (3 : ℕ) • volume (cubeX k) := by gcongr; exact volume_cubeX hk0 hk1

end CubeX

/-- **every member of Goldberg's 6-X fills space** (`r ≠ s`, `r + 2 s ≠ 0`: every trigonal rhombohedron;
`-1/2 < a < 1`) -/
theorem goldberg6X_fillsSpace {r s a : ℝ} (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (ha0 : -1 / 2 < a) (ha1 : a < 1) :
    FillsSpace (goldberg6X r s a) := by
  have ha2 : 0 < a + 2 := by linarith
  set k := (2 * a + 1) / (a + 2)
  have hk0 : 0 ≤ k := div_nonneg (by linarith) ha2.le
  have hk1 : k ≤ 1 := by rw [div_le_one ha2]; linarith
  have h := circ_transfer r s h1 h2 (fun j : Fin 3 => j) (cubeX_tiling hk0 hk1)
  convert h using 1
  rw [cubeX, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg6X]
  congr 1
  simp only [image_insert_eq, image_singleton, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, circE_apply]
  have ha2' : a + 2 ≠ 0 := ha2.ne'
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [circL_apply, k] <;> field_simp <;> ring)

end GoldbergRevisited
