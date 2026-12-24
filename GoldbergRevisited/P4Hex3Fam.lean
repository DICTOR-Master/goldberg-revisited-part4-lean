module

public import GoldbergRevisited.P4HexChart
public import GoldbergRevisited.P4Images
public import GoldbergRevisited.P4Hex2Fam  -- lane import (scripts/chain_tail.py)

@[expose] public section

/-!
# Goldberg's 8-III (the right prisms over the hexagons of the third family): every member fills space

A hexagon `A B C D E F` of the third family has `B = D = F = 2π/3`, `AB = BC`, `CD = DE` and `EF = FA` (Reinhardt's
type 3). Its plane tiling has the group p3: the turns by a third about `B`, `D` and `F`, and three tiles meet at every
corner.

**Normal form.** `B`, `D`, `F` are the corners of an equilateral triangle. In the triangular frame
`(u, v) ↦ (u + v/2, √3/2 · v)` they are `(0, 0)`, `(1, 0)`, `(0, 1)`, the turn by a third about the origin is
`R (u, v) = (-u - v, u)`, and with `A = (a₁, a₂)`: `C = R² A = (a₂, -a₁ - a₂)` and
`E = D + R² (C - D) = (1 - a₁ - a₂, a₁ + 1)`: two parameters, as the type up to similarity. The motions of a cell are
`id, R, R²`; the lattice is `(2, -1), (1, 1)` in the frame, the cell holds three hexagons and the hexagon's area is
that of the rhombus on `B D`, `B F`.

**Proof.** In the frame, where every coordinate is rational in the parameters: the copies cover a ball round each of
their points (`hex_open`, from the star of the base tile, `h3_star`), and their volumes add up to the covolume
(`prism6_volume_le`); `tiling_of_frame_open` carries the tiling to Euclidean coordinates, where the motions are
isometries. The motions are turns about the axis of the prism and translations, so they commute with every
`diag(a, a, c)`: every such image fills space (`h3_image`), which gives every size and every height. The only
hypothesis is that the hexagon is strictly convex. The file is written by `scripts/gen_hexfam.py`, which checks each
identity at random rational parameters before writing it; Lean checks it for all parameters. With Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

section H3

def h3m11 : Fin 3 → ℝ := ![1, -1, 0]
def h3m12 : Fin 3 → ℝ := ![0, -1, 1]
def h3m21 : Fin 3 → ℝ := ![0, 1, -1]
def h3m22 : Fin 3 → ℝ := ![1, 0, -1]

/-- the plane motions in the frame: `id, R, R²` (`k = 0, 1, 2`) followed by the lattice translation
`x₀ (2, -1) + x₁ (1, 1)` -/
def h3map (k : Fin 3) (x0 x1 : ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (h3m11 k * v.1 + h3m12 k * v.2 + 2 * x0 + x1, h3m21 k * v.1 + h3m22 k * v.2 - x0 + x1)

noncomputable def h3M0 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
noncomputable def h3M1 : Fin 3 → Fin 3 → ℝ := ![![(-1), (-1), 0], ![1, 0, 0], ![0, 0, 1]]
noncomputable def h3M2 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![(-1), (-1), 0], ![0, 0, 1]]

theorem h3M0_h (z : Space) : matL h3M0 (matL h3M0 z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, h3M0]

theorem h3M12_h (z : Space) : matL h3M1 (matL h3M2 z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, h3M1, h3M2] <;> ring

theorem h3M21_h (z : Space) : matL h3M2 (matL h3M1 z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, h3M1, h3M2] <;> ring

/-- the three motions of space in the frame (the height kept) -/
noncomputable def h3Fam : Fin 3 → Space ≃ᵃ[ℝ] Space :=
  ![affR h3M0 h3M0 h3M0_h h3M0_h !₂[0, 0, 0], affR h3M1 h3M2 h3M12_h h3M21_h !₂[0, 0, 0],
    affR h3M2 h3M1 h3M21_h h3M12_h !₂[0, 0, 0]]

noncomputable def h3RM0 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
noncomputable def h3RM1 : Fin 3 → Fin 3 → ℝ := ![![(-1/2), ((-1/2) * √3), 0], ![((1/2) * √3), (-1/2), 0], ![0, 0, 1]]
noncomputable def h3RM2 : Fin 3 → Fin 3 → ℝ := ![![(-1/2), ((1/2) * √3), 0], ![((-1/2) * √3), (-1/2), 0], ![0, 0, 1]]

theorem h3RM0_ortho : OrthoR h3RM0 := by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h3RM0]

theorem h3RM1_ortho : OrthoR h3RM1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [OrthoR, h3RM1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (norm_num; done) | ring1 | linear_combination (1/4 : ℝ) * h3 | nlinarith [h3]

theorem h3RM2_ortho : OrthoR h3RM2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [OrthoR, h3RM2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (norm_num; done) | ring1 | linear_combination (1/4 : ℝ) * h3 | nlinarith [h3]

noncomputable def h3R0 : Space ≃ᵃⁱ[ℝ] Space := isoR h3RM0 h3RM0_ortho !₂[0, 0, 0]
noncomputable def h3R1 : Space ≃ᵃⁱ[ℝ] Space := isoR h3RM1 h3RM1_ortho !₂[0, 0, 0]
noncomputable def h3R2 : Space ≃ᵃⁱ[ℝ] Space := isoR h3RM2 h3RM2_ortho !₂[0, 0, 0]

/-- the three motions of space in Euclidean coordinates: the turns by thirds about the axis -/
noncomputable def h3RFam : Fin 3 → Space ≃ᵃⁱ[ℝ] Space := ![h3R0, h3R1, h3R2]

/-- the lattice in the frame -/
noncomputable def h3b (H : ℝ) : Fin 3 → Space := ![!₂[2, -1, 0], !₂[1, 1, 0], !₂[0, 0, H]]

/-- the union of all copies -/
def h3U (a1 a2 H : ℝ) : Set Space :=
  ⋃ k, ⋃ x : Fin 3 → ℤ, latR (h3b H) x +ᵥ h3Fam k '' convexHull ℝ (liftP 0 '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)))

/-- a plane copy of the hexagon -/
def h3PC (a1 a2 : ℝ) (k : Fin 3) (x0 x1 : ℤ) : Set (ℝ × ℝ) :=
  h3map k x0 x1 '' convexHull ℝ ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ))

variable {a1 a2 H : ℝ}

theorem h3cell_apply (k : Fin 3) (v : Space) :
    h3Fam k v = !₂[h3m11 k * v 0 + h3m12 k * v 1, h3m21 k * v 0 + h3m22 k * v 1, v 2] := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [h3Fam, affR_coord, h3M0, h3M1, h3M2, h3m11, h3m12, h3m21, h3m22] <;> ring

theorem h3Fam_vol (k : Fin 3) (S : Set Space) : volume (h3Fam k '' S) = volume S := by
  fin_cases k
  · exact volume_affR_image h3M0 h3M0 h3M0_h h3M0_h _ (by simp [h3M0, rdet] <;> norm_num) S
  · exact volume_affR_image h3M1 h3M2 h3M12_h h3M21_h _ (by simp [h3M1, rdet] <;> norm_num) S
  · exact volume_affR_image h3M2 h3M1 h3M21_h h3M12_h _ (by simp [h3M2, rdet] <;> norm_num) S

theorem h3lat (x : Fin 3 → ℤ) : latR (h3b H) x = !₂[2 * (x 0 : ℝ) + x 1, -(x 0 : ℝ) + x 1, H * x 2] := by
  ext i; fin_cases i <;> simp [latR, h3b, Fin.sum_univ_three] <;> ring

theorem convex_h3PC (k : Fin 3) (x0 x1 : ℤ) : Convex ℝ (h3PC a1 a2 k x0 x1) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v, convex_convexHull ℝ _ hu hv ha hb hab, ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  ext <;> simp [h3map] <;> ring

theorem h3mem {k : Fin 3} {x0 x1 : ℤ} {u V : ℝ × ℝ} (hV : V ∈ ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)))
    (h : u = h3map k x0 x1 V) : u ∈ h3PC a1 a2 k x0 x1 :=
  h ▸ mem_image_of_mem _ (subset_convexHull ℝ _ hV)

/-- **columns**: every point over a plane copy lies in the union (the height reduced by the vertical lattice) -/
theorem h3_col (hH : 0 < H) (k : Fin 3) (x0 x1 : ℤ) (w : Space) (hw : (w 0, w 1) ∈ h3PC a1 a2 k x0 x1) :
    w ∈ h3U a1 a2 H := by
  obtain ⟨r, hr, he⟩ := hw
  have e0 := congrArg Prod.fst he
  have e1 := congrArg Prod.snd he
  simp only [h3map] at e0 e1
  set m := ⌊w 2 / H⌋ with hm
  have hm1 : (m : ℝ) * H ≤ w 2 := by
    have := Int.floor_le (w 2 / H); rwa [le_div_iff₀ hH] at this
  have hm2 : w 2 < ((m : ℝ) + 1) * H := by
    have := Int.lt_floor_add_one (w 2 / H); rwa [div_lt_iff₀ hH] at this
  have hv : !₂[r.1, r.2, w 2 - m * H] ∈ convexHull ℝ (liftP 0 '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ))) :=
    prism_mem hH hr (by linarith) (by nlinarith)
  refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨![x0, x1, m], ?_⟩⟩
  refine Set.mem_vadd_set.2 ⟨_, mem_image_of_mem _ hv, ?_⟩
  rw [h3cell_apply, h3lat]
  ext i; fin_cases i
  · simp [vadd_eq_add]; linarith
  · simp [vadd_eq_add]; linarith
  · simp [vadd_eq_add]; ring

theorem h3PC_sub_W (hH : 0 < H) (k : Fin 3) (x0 x1 : ℤ) : h3PC a1 a2 k x0 x1 ⊆ colW (h3U a1 a2 H) :=
  fun _ hu w hw => h3_col hH k x0 x1 w (hw ▸ hu)

theorem h3U_mem {k : Fin 3} (x : Fin 3 → ℤ) {v0 w : Space} (hv0 : v0 ∈ convexHull ℝ (liftP 0 '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ))))
    (hw : w = latR (h3b H) x +ᵥ h3Fam k v0) : w ∈ h3U a1 a2 H :=
  mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨x, Set.mem_vadd_set.2 ⟨_, mem_image_of_mem _ hv0, hw.symm⟩⟩⟩

/-- the motions keep the union -/
theorem h3U_inv (k : Fin 3) (x : Fin 3 → ℤ) {v : Space} (hv : v ∈ h3U a1 a2 H) :
    latR (h3b H) x +ᵥ h3Fam k v ∈ h3U a1 a2 H := by
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hv
  obtain ⟨x', hx'⟩ := mem_iUnion.1 hk'
  obtain ⟨_, ⟨v0, hv0, rfl⟩, rfl⟩ := Set.mem_vadd_set.1 hx'
  fin_cases k <;> fin_cases k'
  · exact h3U_mem (k := 0) ![x 0 + x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)
  · exact h3U_mem (k := 1) ![x 0 + x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)
  · exact h3U_mem (k := 2) ![x 0 + x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)
  · exact h3U_mem (k := 1) ![x 0 - x' 0 - x' 1, x 1 + x' 0, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)
  · exact h3U_mem (k := 2) ![x 0 - x' 0 - x' 1, x 1 + x' 0, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)
  · exact h3U_mem (k := 0) ![x 0 - x' 0 - x' 1, x 1 + x' 0, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)
  · exact h3U_mem (k := 2) ![x 0 + x' 1, x 1 - x' 0 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)
  · exact h3U_mem (k := 0) ![x 0 + x' 1, x 1 - x' 0 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)
  · exact h3U_mem (k := 1) ![x 0 + x' 1, x 1 - x' 0 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h3cell_apply, h3lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h3m11, h3m12, h3m21, h3m22] <;> ring)

/-! ## The six tiles round the base tile -/

/-- point identities: coordinates -/
macro "h3eq" : tactic => `(tactic| (ext <;> simp [h3map, h3m11, h3m12, h3m21, h3m22, Octahedra.hex3Pts] <;> ring))

/-- cone identities: coordinates -/
macro "h3cr" : tactic => `(tactic| (simp [cr2, Octahedra.hex3Pts] <;> ring))

theorem h3_fan : cr2 ((Octahedra.hex3Pts a1 a2 1) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 0)) + cr2 ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 0)) +
    cr2 ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 0)) + cr2 ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 0)) = 2 := by
  h3cr

set_option maxHeartbeats 2000000 in
/-- **the star of the base tile**: the tile across each side, and the third edge at each corner -/
theorem h3_star (hH : 0 < H) (hc : CP6 (Octahedra.hex3Pts a1 a2 0) (Octahedra.hex3Pts a1 a2 1) (Octahedra.hex3Pts a1 a2 2) (Octahedra.hex3Pts a1 a2 3) (Octahedra.hex3Pts a1 a2 4) (Octahedra.hex3Pts a1 a2 5)) :
    HexStar (colW (h3U a1 a2 H)) (convexHull ℝ ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ))) (Octahedra.hex3Pts a1 a2 0) (Octahedra.hex3Pts a1 a2 1) (Octahedra.hex3Pts a1 a2 2) (Octahedra.hex3Pts a1 a2 3) (Octahedra.hex3Pts a1 a2 4) (Octahedra.hex3Pts a1 a2 5)
      (h3PC a1 a2 1 (0) (0)) (h3PC a1 a2 2 (0) (0)) (h3PC a1 a2 1 (1) (0)) (h3PC a1 a2 2 (0) (1)) (h3PC a1 a2 1 (0) (1)) (h3PC a1 a2 2 (-1) (1))
      ((-1, 1) : ℝ × ℝ) ((-a1 - a2, a1) : ℝ × ℝ) ((1, -1) : ℝ × ℝ) ((a1 + 2, a2 - 1) : ℝ × ℝ) ((1, 1) : ℝ × ℝ) ((a2 - 1, 2 - a1 - a2) : ℝ × ℝ) := by
  have hc' := hc
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24⟩ := hc'
  refine ⟨hc, fun y hy => h3PC_sub_W hH 0 0 0 ⟨y, hy, by ext <;> simp [h3map, h3m11, h3m12, h3m21, h3m22]⟩, convex_convexHull ℝ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact ⟨h3PC_sub_W hH 1 (0) (0), convex_h3PC 1 (0) (0),
      h3mem (V := (Octahedra.hex3Pts a1 a2 2)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 1)) (by simp) (by h3eq),
      h3mem (V := (Octahedra.hex3Pts a1 a2 3)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 0)) (by simp) (by h3eq)⟩
  · exact ⟨h3PC_sub_W hH 2 (0) (0), convex_h3PC 2 (0) (0),
      h3mem (V := (Octahedra.hex3Pts a1 a2 1)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 0)) (by simp) (by h3eq),
      h3mem (V := (Octahedra.hex3Pts a1 a2 2)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 5)) (by simp) (by h3eq)⟩
  · exact ⟨h3PC_sub_W hH 1 (1) (0), convex_h3PC 1 (1) (0),
      h3mem (V := (Octahedra.hex3Pts a1 a2 4)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 3)) (by simp) (by h3eq),
      h3mem (V := (Octahedra.hex3Pts a1 a2 5)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 2)) (by simp) (by h3eq)⟩
  · exact ⟨h3PC_sub_W hH 2 (0) (1), convex_h3PC 2 (0) (1),
      h3mem (V := (Octahedra.hex3Pts a1 a2 3)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 2)) (by simp) (by h3eq),
      h3mem (V := (Octahedra.hex3Pts a1 a2 4)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 1)) (by simp) (by h3eq)⟩
  · exact ⟨h3PC_sub_W hH 1 (0) (1), convex_h3PC 1 (0) (1),
      h3mem (V := (Octahedra.hex3Pts a1 a2 0)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 5)) (by simp) (by h3eq),
      h3mem (V := (Octahedra.hex3Pts a1 a2 1)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 4)) (by simp) (by h3eq)⟩
  · exact ⟨h3PC_sub_W hH 2 (-1) (1), convex_h3PC 2 (-1) (1),
      h3mem (V := (Octahedra.hex3Pts a1 a2 5)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 4)) (by simp) (by h3eq),
      h3mem (V := (Octahedra.hex3Pts a1 a2 0)) (by simp) (by h3eq), h3mem (V := (Octahedra.hex3Pts a1 a2 3)) (by simp) (by h3eq)⟩
  · have e : cr2 ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 0)) (((-1, 1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 0)) = cr2 ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 4)) ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 4)) := by h3cr
    rw [e]; exact t20
  · have e : cr2 ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 1)) (((-a1 - a2, a1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 1)) = cr2 ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 1)) ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 1)) := by h3cr
    rw [e]; exact t8
  · have e : cr2 ((Octahedra.hex3Pts a1 a2 1) - (Octahedra.hex3Pts a1 a2 2)) (((1, -1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 2)) = cr2 ((Octahedra.hex3Pts a1 a2 1) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 0)) := by h3cr
    rw [e]; exact t4
  · have e : cr2 ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 3)) (((a1 + 2, a2 - 1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 3)) = cr2 ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 3)) ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 3)) := by h3cr
    rw [e]; exact t16
  · have e : cr2 ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 4)) (((1, 1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 4)) = cr2 ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 2)) ((Octahedra.hex3Pts a1 a2 1) - (Octahedra.hex3Pts a1 a2 2)) := by h3cr
    rw [e]; exact t12
  · have e : cr2 ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 5)) (((a2 - 1, 2 - a1 - a2) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 5)) = cr2 ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 5)) ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 5)) := by h3cr
    rw [e]; exact t24
  · have e : cr2 (((-1, 1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 1) - (Octahedra.hex3Pts a1 a2 0)) = cr2 ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 2)) ((Octahedra.hex3Pts a1 a2 1) - (Octahedra.hex3Pts a1 a2 2)) := by h3cr
    rw [e]; exact t12
  · have e : cr2 (((-a1 - a2, a1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 1)) ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 1)) = cr2 ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 1)) ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 1)) := by h3cr
    rw [e]; exact t8
  · have e : cr2 (((1, -1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 2)) ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 2)) = cr2 ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 4)) ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 4)) := by h3cr
    rw [e]; exact t20
  · have e : cr2 (((a1 + 2, a2 - 1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 3)) ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 3)) = cr2 ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 3)) ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 3)) := by h3cr
    rw [e]; exact t16
  · have e : cr2 (((1, 1) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 4)) ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 4)) = cr2 ((Octahedra.hex3Pts a1 a2 1) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 0)) := by h3cr
    rw [e]; exact t4
  · have e : cr2 (((a2 - 1, 2 - a1 - a2) : ℝ × ℝ) - (Octahedra.hex3Pts a1 a2 5)) ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 5)) = cr2 ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 5)) ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 5)) := by h3cr
    rw [e]; exact t24

/-! ## The tiling -/

theorem h3_open (hH : 0 < H) (hc : CP6 (Octahedra.hex3Pts a1 a2 0) (Octahedra.hex3Pts a1 a2 1) (Octahedra.hex3Pts a1 a2 2) (Octahedra.hex3Pts a1 a2 3) (Octahedra.hex3Pts a1 a2 4) (Octahedra.hex3Pts a1 a2 5)) :
    ∀ z ∈ h3U a1 a2 H, ∃ ε > 0, Metric.ball z ε ⊆ h3U a1 a2 H :=
  hex_open hH (fun k => ⇑(h3Fam k)) (h3b H)
    (fun k => ⟨(h3Fam k).symm, (h3Fam k).symm.continuous_of_finiteDimensional, (h3Fam k).apply_symm_apply,
      (h3Fam k).symm_apply_apply⟩)
    (h3_star hH hc) (fun k x _ hv => h3U_inv k x hv)

theorem h3_fan_pos (hc : CP6 (Octahedra.hex3Pts a1 a2 0) (Octahedra.hex3Pts a1 a2 1) (Octahedra.hex3Pts a1 a2 2) (Octahedra.hex3Pts a1 a2 3) (Octahedra.hex3Pts a1 a2 4) (Octahedra.hex3Pts a1 a2 5)) : (0 : ℝ) < 2 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24⟩ := hc
  have e2 : cr2 ((Octahedra.hex3Pts a1 a2 2) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 0)) = cr2 ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 2)) ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 2)) := by h3cr
  have e3 : cr2 ((Octahedra.hex3Pts a1 a2 3) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 0)) = cr2 ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 3)) ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 3)) := by h3cr
  have e4 : cr2 ((Octahedra.hex3Pts a1 a2 4) - (Octahedra.hex3Pts a1 a2 0)) ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 0)) = cr2 ((Octahedra.hex3Pts a1 a2 5) - (Octahedra.hex3Pts a1 a2 4)) ((Octahedra.hex3Pts a1 a2 0) - (Octahedra.hex3Pts a1 a2 4)) := by h3cr
  have := @h3_fan a1 a2
  linarith

theorem h3_rdet : rdet (h3b H 0) (h3b H 1) (h3b H 2) = 3 * H := by
  simp [rdet, h3b]; ring

theorem h3_vol (hH : 0 < H) (hc : CP6 (Octahedra.hex3Pts a1 a2 0) (Octahedra.hex3Pts a1 a2 1) (Octahedra.hex3Pts a1 a2 2) (Octahedra.hex3Pts a1 a2 3) (Octahedra.hex3Pts a1 a2 4) (Octahedra.hex3Pts a1 a2 5)) :
    ∑ k, volume (h3Fam k '' convexHull ℝ (liftP 0 '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)))) ≤
      ENNReal.ofReal |rdet (h3b H 0) (h3b H 1) (h3b H 2)| := by
  have hv := prism6_volume_le hc hH
  rw [h3_fan] at hv
  simp only [Fin.sum_univ_three, h3Fam_vol]
  rw [h3_rdet, abs_of_pos (by positivity)]
  calc _ ≤ ENNReal.ofReal (2 * H / 2) + ENNReal.ofReal (2 * H / 2) + ENNReal.ofReal (2 * H / 2) := by gcongr
    _ = ENNReal.ofReal (3 * H) := by
        have h0 : (0 : ℝ) ≤ 2 * H / 2 := by positivity
        rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) h0]
        congr 1; ring

/-- the tiling in Euclidean coordinates -/
theorem h3_isTiling (hH : 0 < H) (hc : CP6 (Octahedra.hex3Pts a1 a2 0) (Octahedra.hex3Pts a1 a2 1) (Octahedra.hex3Pts a1 a2 2) (Octahedra.hex3Pts a1 a2 3) (Octahedra.hex3Pts a1 a2 4) (Octahedra.hex3Pts a1 a2 5)) :
    IsTiling (hexF '' convexHull ℝ (liftP 0 '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)))) (fun ix : Fin 3 × (Fin 3 → ℤ) =>
      (h3RFam ix.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR (fun i => hexF (h3b H i)) ix.2))) := by
  have hb : rdet (h3b H 0) (h3b H 1) (h3b H 2) ≠ 0 := by rw [h3_rdet]; positivity
  have hS : ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)).Finite := by simp
  have hfin : (liftP 0 '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ))).Finite := (hS.image _).union (hS.image _)
  refine tiling_of_frame_open hexF hb (hfin.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    ⟨_, subset_convexHull ℝ _ (Or.inl (mem_image_of_mem _ (by simp : (Octahedra.hex3Pts a1 a2 0) ∈ ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)))))⟩ h3Fam h3RFam ?_
    (h3_open hH hc) (h3_vol hH hc)
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro k z
  fin_cases k <;> (ext i; fin_cases i <;> simp [isoR_coord, hexF_apply, h3RFam, h3R0, h3R1, h3R2, h3RM0, h3RM1, h3RM2, h3cell_apply, h3m11, h3m12, h3m21, h3m22] <;> ring_nf <;> (try simp only [h3']) <;> (try ring))

/-- **every image under `diag(a, a, c)` of the prism of height `H` over every strictly convex hexagon of the third
family fills space** -/
theorem h3_image (hH : 0 < H) (hc : CP6 (Octahedra.hex3Pts a1 a2 0) (Octahedra.hex3Pts a1 a2 1) (Octahedra.hex3Pts a1 a2 2) (Octahedra.hex3Pts a1 a2 3) (Octahedra.hex3Pts a1 a2 4) (Octahedra.hex3Pts a1 a2 5)) {a c : ℝ} (ha : a ≠ 0) (hc' : c ≠ 0) :
    FillsSpace (dE ha hc' '' (hexF '' convexHull ℝ (liftP 0 '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex3Pts a1 a2 0), (Octahedra.hex3Pts a1 a2 1), (Octahedra.hex3Pts a1 a2 2), (Octahedra.hex3Pts a1 a2 3), (Octahedra.hex3Pts a1 a2 4), (Octahedra.hex3Pts a1 a2 5)} : Set (ℝ × ℝ))))) := by
  refine fillsSpace_image_of_conj h3RFam ![isoR h3RM0 h3RM0_ortho (dE ha hc' (h3R0 0)), isoR h3RM1 h3RM1_ortho (dE ha hc' (h3R1 0)), isoR h3RM2 h3RM2_ortho (dE ha hc' (h3R2 0))]
    (fun i => hexF (h3b H i)) (dE ha hc') (h3_isTiling hH hc) ?_
  intro j z
  fin_cases j
  · exact isoR_conj _ h3RM0 h3RM0_ortho _ z (fun w => by ext i; fin_cases i <;> simp [matL_apply, h3RM0, dE_apply])
  · exact isoR_conj _ h3RM1 h3RM1_ortho _ z (fun w => by ext i; fin_cases i <;> simp [matL_apply, h3RM1, dE_apply] <;> ring)
  · exact isoR_conj _ h3RM2 h3RM2_ortho _ z (fun w => by ext i; fin_cases i <;> simp [matL_apply, h3RM2, dE_apply] <;> ring)

end H3

/-- **8-III, every member**: every image under `diag(a, a, c)` of the right prism over every strictly convex hexagon
of the third family fills space (every size and every height) -/
theorem goldberg8IIIfam_image (a1 a2 : ℝ) (hc : Octahedra.ConvexPos6 (Octahedra.hex3Pts a1 a2)) {a c : ℝ} (ha : a ≠ 0)
    (hc' : c ≠ 0) : FillsSpace (dE ha hc' '' (hexF '' Octahedra.hexPrism (Octahedra.hex3Pts a1 a2) 1)) :=
  h3_image one_pos (cp6_of_pos _ hc) ha hc'

/-- **the hypotheses are met**: a member -/
example : FillsSpace (dE (one_ne_zero (α := ℝ)) (one_ne_zero (α := ℝ)) '' (hexF '' Octahedra.hexPrism (Octahedra.hex3Pts (-1/3) (2/3)) 1)) :=
  goldberg8IIIfam_image _ _ (by
    intro i j h1 h2
    fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (simp [Octahedra.hex3Pts] <;> norm_num)) _ _

end GoldbergRevisited
