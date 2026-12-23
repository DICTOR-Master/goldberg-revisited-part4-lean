module

public import GoldbergRevisited.HexaHouse
public import GoldbergRevisited.PentaCuts  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-I (every quadrilateral prism): every member fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §3 and table p. 100, 6-I: every quadrilateral
prism fills space (columns over the plane tiling of the quadrilateral by half-turns about the midpoints of its
edges). Base `A = 0`, `B = (b₁, 0, 0)`, `C = (c₁, c₂, 0)`, `D = (d₁, d₂, 0)` (a convex quadrilateral, counterclockwise:
`b₁, c₂, d₂ > 0`, left turns at `C` and `D`), lateral vector `E = (e₁, e₂, e₃)`, `e₃ ≠ 0`.

**Proof.** The prism and its point reflection in the centre of its lateral face over `AB` (or over `CD`) form a
prism over a centrally symmetric hexagon, which is convex when the angles at `A` and `B` (or at `C` and `D`) add up to
at most `π`; one of the two always holds. The hexagonal prism tiles by its lattice (`HexData.fillsSpace`).

* `hexOf f₁ f₂ f₃ E o`: the slab data of the prism over the centrally symmetric hexagon with centre `o` and
  consecutive edge vectors `f₁, f₂, f₃` (in a plane through `o`), lateral vector `E`, for any such hexagon with
  `D₁₂ = det(f₁, f₂, E) > 0`, `D₁₃ = det(f₁, f₃, E) ≥ 0`, `D₂₃ = det(f₂, f₃, E) ≥ 0`, `D₁₃ + D₂₃ > 0` (convexity);
  `hexPt x₁ x₂ x₃ t = o + x₁ f₁ + x₂ f₂ + x₃ f₃ + t E`; the twelve corners (`xᵢ = ±1/2`, `t = 0, 1`) lie in the
  prism (`hexPt_mem`), and the point reflection in the centre `o + E/2` maps `hexPt x t` to `hexPt (-x) (1 - t)`.
* For `e₃ < 0` the prism is the mirror image (in `z = 0`) of the prism with `-e₃`.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

theorem pt3_add (a b c a' b' c' : ℝ) : (!₂[a, b, c] : Space) + !₂[a', b', c'] = !₂[a + a', b + b', c + c'] := by
  ext i; fin_cases i <;> simp

section HexOf

variable (f₁ f₂ f₃ E o : Space)

noncomputable def hexN0 : Space := (1 / (rdet f₁ f₂ E + rdet f₁ f₃ E)) • crossR E f₁
noncomputable def hexN1 : Space := (1 / (-(rdet f₁ f₂ E + rdet f₂ f₃ E))) • crossR E f₂
noncomputable def hexN2 : Space := (1 / (-(rdet f₁ f₃ E + rdet f₂ f₃ E))) • crossR E f₃
noncomputable def hexN3 : Space := (1 / rdet f₁ f₂ E) • crossR f₁ f₂

/-- the slab normals of the prism over a centrally symmetric hexagon -/
noncomputable def hexN : Fin 4 → Space :=
  ![hexN0 f₁ f₂ f₃ E, hexN1 f₁ f₂ f₃ E, hexN2 f₁ f₂ f₃ E, hexN3 f₁ f₂ E]

/-- a point in the hexagon coordinates -/
def hexPt (x₁ x₂ x₃ t : ℝ) : Space := o + x₁ • f₁ + x₂ • f₂ + x₃ • f₃ + t • E

variable {f₁ f₂ f₃ E}

theorem inner_crossR_add (x y z w : Space) : inner ℝ (crossR x y) (z + w) = rdet x y z + rdet x y w := by
  rw [inner_add_right, inner_crossR, inner_crossR]

/-- the slab data, for a convex hexagon -/
noncomputable def hexOf (h12 : 0 < rdet f₁ f₂ E) (h13 : 0 ≤ rdet f₁ f₃ E) (h23 : 0 ≤ rdet f₂ f₃ E)
    (h33 : 0 < rdet f₁ f₃ E + rdet f₂ f₃ E) (hcop : rdet f₁ f₂ f₃ = 0) : HexData where
  b := ![f₁ + f₂, f₂ + f₃, E]
  N := hexN f₁ f₂ f₃ E
  c := ![inner ℝ (hexN f₁ f₂ f₃ E 0) o, inner ℝ (hexN f₁ f₂ f₃ E 1) o, inner ℝ (hexN f₁ f₂ f₃ E 2) o,
    inner ℝ (hexN f₁ f₂ f₃ E 3) o + 1 / 2]
  a := rdet f₁ f₂ E / (rdet f₁ f₂ E + rdet f₁ f₃ E)
  u := rdet f₁ f₂ E / (rdet f₁ f₂ E + rdet f₂ f₃ E)
  β := rdet f₂ f₃ E / (rdet f₁ f₃ E + rdet f₂ f₃ E)
  ha := by positivity
  hu0 := by positivity
  hu1 := by rw [div_le_one (by positivity)]; linarith
  v0 := by
    have h1 : rdet f₁ f₂ E + rdet f₁ f₃ E ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hexN, hexN0, hexN1, hexN2, hexN3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, real_inner_smul_left, inner_crossR] <;> field_simp <;>
      simp only [rdet, PiLp.add_apply] <;> ring
  v1 := by
    have h1 : -(rdet f₁ f₂ E + rdet f₂ f₃ E) ≠ 0 := by
      have : 0 < rdet f₁ f₂ E + rdet f₂ f₃ E := by positivity
      linarith
    have h2 : rdet f₁ f₂ E + rdet f₂ f₃ E ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hexN, hexN0, hexN1, hexN2, hexN3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, real_inner_smul_left, inner_crossR] <;> field_simp <;>
      simp only [rdet, PiLp.add_apply] <;> ring
  v2 := by
    have h1 : -(rdet f₁ f₃ E + rdet f₂ f₃ E) ≠ 0 := by linarith
    have h2 : rdet f₁ f₃ E + rdet f₂ f₃ E ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hexN, hexN0, hexN1, hexN2, hexN3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, real_inner_smul_left, inner_crossR] <;> field_simp <;>
      simp only [rdet, PiLp.add_apply] <;> ring
  v3 := by
    have h1 : rdet f₁ f₂ E ≠ 0 := h12.ne'
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hexN, hexN0, hexN1, hexN2, hexN3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, real_inner_smul_left, inner_crossR] <;>
      field_simp <;> simp only [rdet, PiLp.add_apply] at hcop ⊢ <;>
      first | ring1 | linear_combination hcop | linear_combination -hcop

end HexOf

section HexPt

variable {f₁ f₂ f₃ E : Space} (o : Space) (h12 : 0 < rdet f₁ f₂ E) (h13 : 0 ≤ rdet f₁ f₃ E)
  (h23 : 0 ≤ rdet f₂ f₃ E) (h33 : 0 < rdet f₁ f₃ E + rdet f₂ f₃ E) (hcop : rdet f₁ f₂ f₃ = 0)
include h12 h13 h23 h33 hcop

theorem hexPt_mem (x₁ x₂ x₃ t : ℝ)
    (c₁ : |x₂ * rdet f₁ f₂ E + x₃ * rdet f₁ f₃ E| ≤ (rdet f₁ f₂ E + rdet f₁ f₃ E) / 2)
    (c₂ : |x₁ * rdet f₁ f₂ E - x₃ * rdet f₂ f₃ E| ≤ (rdet f₁ f₂ E + rdet f₂ f₃ E) / 2)
    (c₃ : |x₁ * rdet f₁ f₃ E + x₂ * rdet f₂ f₃ E| ≤ (rdet f₁ f₃ E + rdet f₂ f₃ E) / 2)
    (c₄ : |t - 1 / 2| ≤ 1 / 2) :
    hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t ∈ (hexOf o h12 h13 h23 h33 hcop).box := by
  have k1 : 0 < rdet f₁ f₂ E + rdet f₁ f₃ E := by positivity
  have k2 : 0 < rdet f₁ f₂ E + rdet f₂ f₃ E := by positivity
  simp only [HexData.box, mem_iInter]
  intro i
  rw [mem_slab]
  fin_cases i
  · show |inner ℝ (hexN0 f₁ f₂ f₃ E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) - inner ℝ (hexN0 f₁ f₂ f₃ E) o| ≤ 1 / 2
    have e : inner ℝ (hexN0 f₁ f₂ f₃ E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) - inner ℝ (hexN0 f₁ f₂ f₃ E) o =
        (x₂ * rdet f₁ f₂ E + x₃ * rdet f₁ f₃ E) / (rdet f₁ f₂ E + rdet f₁ f₃ E) := by
      have := k1.ne'
      simp only [hexN0, hexPt, real_inner_smul_left, inner_add_right, inner_smul_right, inner_crossR]
      field_simp
      simp only [rdet]
      ring
    rw [e, abs_div, abs_of_pos k1, div_le_iff₀ k1]; linarith
  · show |inner ℝ (hexN1 f₁ f₂ f₃ E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) - inner ℝ (hexN1 f₁ f₂ f₃ E) o| ≤ 1 / 2
    have e : inner ℝ (hexN1 f₁ f₂ f₃ E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) - inner ℝ (hexN1 f₁ f₂ f₃ E) o =
        (x₁ * rdet f₁ f₂ E - x₃ * rdet f₂ f₃ E) / (rdet f₁ f₂ E + rdet f₂ f₃ E) := by
      have := k2.ne'
      have k2' : -(rdet f₁ f₂ E + rdet f₂ f₃ E) ≠ 0 := by linarith
      simp only [hexN1, hexPt, real_inner_smul_left, inner_add_right, inner_smul_right, inner_crossR]
      field_simp
      simp only [rdet]
      ring
    rw [e, abs_div, abs_of_pos k2, div_le_iff₀ k2]; linarith
  · show |inner ℝ (hexN2 f₁ f₂ f₃ E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) - inner ℝ (hexN2 f₁ f₂ f₃ E) o| ≤ 1 / 2
    have e : inner ℝ (hexN2 f₁ f₂ f₃ E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) - inner ℝ (hexN2 f₁ f₂ f₃ E) o =
        (x₁ * rdet f₁ f₃ E + x₂ * rdet f₂ f₃ E) / (rdet f₁ f₃ E + rdet f₂ f₃ E) := by
      have := h33.ne'
      have k3' : -(rdet f₁ f₃ E + rdet f₂ f₃ E) ≠ 0 := by linarith
      simp only [hexN2, hexPt, real_inner_smul_left, inner_add_right, inner_smul_right, inner_crossR]
      field_simp
      simp only [rdet]
      ring
    rw [e, abs_div, abs_of_pos h33, div_le_iff₀ h33]; linarith
  · show |inner ℝ (hexN3 f₁ f₂ E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) - (inner ℝ (hexN3 f₁ f₂ E) o + 1 / 2)| ≤ 1 / 2
    have e : inner ℝ (hexN3 f₁ f₂ E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) - (inner ℝ (hexN3 f₁ f₂ E) o + 1 / 2) =
        t - 1 / 2 := by
      have k4 : rdet f₁ f₂ E ≠ 0 := h12.ne'
      simp only [hexN3, hexPt, real_inner_smul_left, inner_add_right, inner_smul_right, inner_crossR]
      field_simp
      simp only [rdet] at hcop ⊢
      first | linear_combination (x₃ * 4) * hcop | linear_combination (-(x₃ * 4)) * hcop |
        linear_combination (x₃ * 2) * hcop | linear_combination (-(x₃ * 2)) * hcop |
        linear_combination x₃ * hcop | linear_combination (-x₃) * hcop
    rw [e]; exact c₄

/-- the twelve corners of the hexagonal prism lie in it -/
theorem hexPt_corner_mem {x₁ x₂ x₃ t : ℝ}
    (hx : (x₁, x₂, x₃) ∈ ({(-1 / 2, -1 / 2, -1 / 2), (1 / 2, -1 / 2, -1 / 2), (1 / 2, 1 / 2, -1 / 2),
      (1 / 2, 1 / 2, 1 / 2), (-1 / 2, 1 / 2, 1 / 2), (-1 / 2, -1 / 2, 1 / 2)} : Set (ℝ × ℝ × ℝ)))
    (ht : t = 0 ∨ t = 1) : hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t ∈ (hexOf o h12 h13 h23 h33 hcop).box := by
  have c₄ : |t - 1 / 2| ≤ 1 / 2 := by rcases ht with rfl | rfl <;> norm_num [abs_le]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hx
  apply hexPt_mem o h12 h13 h23 h33 hcop x₁ x₂ x₃ t _ _ _ c₄ <;>
  rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;> rw [abs_le] <;> constructor <;> linarith

end HexPt

/-- the point reflection in the centre `o + E/2` maps `hexPt x t` to `hexPt (-x) (1 - t)` -/
theorem negI_hexPt (f₁ f₂ f₃ E o : Space) (x₁ x₂ x₃ t : ℝ) :
    isoR negI negI_ortho ((2 : ℝ) • o + E) (hexPt f₁ f₂ f₃ E o x₁ x₂ x₃ t) =
      hexPt f₁ f₂ f₃ E o (-x₁) (-x₂) (-x₃) (1 - t) := by
  ext i
  fin_cases i <;> simp [isoR_coord, negI, hexPt] <;> ring

/-! ## The quadrilateral prism -/

section Quad

variable {b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ}

/-- the two triangular prisms of the quadrilateral prism (diagonal `AC`) -/
theorem quad_volume (hb : 0 < b₁) (hc : 0 < c₂) (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : 0 < e₃) :
    ENNReal.ofReal (e₃ * b₁ * c₂ / 2) + ENNReal.ofReal (e₃ * (c₁ * d₂ - c₂ * d₁) / 2) ≤
      volume (goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) := by
  set E : Space := !₂[e₁, e₂, e₃]
  set O1 : Fin 3 → Space := ![!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0]]
  set O2 : Fin 3 → Space := ![!₂[0, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, 0]]
  set T1 := tp O1 E (fun _ => 0) (fun i => (fun _ => (0 : ℝ)) i + 1)
  set T2 := tp O2 E (fun _ => 0) (fun i => (fun _ => (0 : ℝ)) i + 1)
  have hsub : T1 ∪ T2 ⊆ goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ := by
    apply union_subset <;> apply convexHull_mono <;>
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O1, O2, E, pt3_add]
  have hN : crossR E !₂[c₁, c₂, 0] ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : Space => z 0) h
    have h1 := congrArg (fun z : Space => z 1) h
    simp [crossR, E] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> nlinarith
  have n12 : volume (T1 ∩ T2) = 0 := by
    apply null_of_sides hN (c := 0)
    · intro z hz; refine hull_inner_le ?_ z hz
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O1, inner3, crossR, E] <;> nlinarith [mul_pos he hb]
    · intro z hz; refine hull_inner_ge ?_ z hz
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;> simp [O2, inner3, crossR, E] <;> nlinarith [mul_pos he hD]
  have hU : volume (T1 ∪ T2) = volume T1 + volume T2 :=
    measure_union₀ (isCompact_tp _ _ _ _).isClosed.measurableSet.nullMeasurableSet n12
  have v1 := volume_tp_par_ge O1 E (fun _ => 0) 1
  have v2 := volume_tp_par_ge O2 E (fun _ => 0) 1
  have r1 : rdet (O1 1 - O1 0) (O1 2 - O1 0) E = e₃ * b₁ * c₂ := by simp [rdet, O1, E]; ring
  have r2 : rdet (O2 1 - O2 0) (O2 2 - O2 0) E = e₃ * (c₁ * d₂ - c₂ * d₁) := by simp [rdet, O2, E]; ring
  rw [r1, one_mul, abs_of_pos (by positivity)] at v1
  rw [r2, one_mul, abs_of_pos (by positivity)] at v2
  refine le_trans ?_ (measure_mono hsub)
  rw [hU]
  gcongr

theorem quad_rho_volume (o : Space) (hb : 0 < b₁) (hc : 0 < c₂) (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : 0 < e₃) :
    ENNReal.ofReal |e₃ * b₁ * c₂ + e₃ * (c₁ * d₂ - c₂ * d₁)| ≤ ∑ k : Fin 2,
      volume (![AffineIsometryEquiv.refl ℝ Space, isoR negI negI_ortho o] k '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) := by
  have hv := quad_volume (e₁ := e₁) (e₂ := e₂) hb hc hD he
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, AffineIsometryEquiv.coe_refl, image_id,
    volume_negI_image]
  rw [abs_of_pos (by positivity), show e₃ * b₁ * c₂ + e₃ * (c₁ * d₂ - c₂ * d₁) =
    (e₃ * b₁ * c₂ / 2 + e₃ * (c₁ * d₂ - c₂ * d₁) / 2) + (e₃ * b₁ * c₂ / 2 + e₃ * (c₁ * d₂ - c₂ * d₁) / 2) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr

theorem quad_null1 (hb : 0 < b₁) (hc : 0 < c₂) (hd : 0 < d₂) (hC : 0 < (c₁ - b₁) * (d₂ - c₂) - c₂ * (d₁ - c₁))
    (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : 0 < e₃) :
    volume (isoR negI negI_ortho !₂[b₁ + e₁, e₂, e₃] '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ∩
      goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) = 0 := by
  have hv : ∀ z : Space, inner ℝ (crossR !₂[e₁, e₂, e₃] !₂[b₁, 0, 0]) z = b₁ * (e₃ * z 1 - e₂ * z 2) := by
    intro z; rw [inner_crossR]; simp [rdet]; ring
  have hN : crossR !₂[e₁, e₂, e₃] !₂[b₁, 0, 0] ≠ 0 := by
    intro h
    have := hv !₂[c₁, c₂, 0]
    rw [h, inner_zero_left] at this
    have e1 : (!₂[c₁, c₂, 0] : Space) 1 = c₂ := rfl
    have e2 : (!₂[c₁, c₂, 0] : Space) 2 = 0 := rfl
    rw [e1, e2] at this
    nlinarith [mul_pos (mul_pos hb he) hc]
  rw [goldberg6I, image_hull]
  apply null_of_sides hN (c := 0)
  · intro z hz; refine hull_inner_le ?_ z hz
    rintro _ ⟨v, hv', rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hv'
    rw [hv]
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isoR_coord, negI] <;>
      nlinarith [mul_pos (mul_pos hb he) hc, mul_pos (mul_pos hb he) hd]
  · intro z hz; refine hull_inner_ge ?_ z hz
    intro v hv'
    simp only [mem_insert_iff, mem_singleton_iff] at hv'
    rw [hv]
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;>
      nlinarith [mul_pos (mul_pos hb he) hc, mul_pos (mul_pos hb he) hd]

theorem quad_null2 (hb : 0 < b₁) (hc : 0 < c₂) (hd : 0 < d₂) (hC : 0 < (c₁ - b₁) * (d₂ - c₂) - c₂ * (d₁ - c₁))
    (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : 0 < e₃) :
    volume (isoR negI negI_ortho !₂[c₁ + d₁ + e₁, c₂ + d₂ + e₂, e₃] '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ∩
      goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) = 0 := by
  have hv : ∀ z : Space, inner ℝ (crossR !₂[e₁, e₂, e₃] !₂[d₁ - c₁, d₂ - c₂, 0]) z =
      e₁ * (d₂ - c₂) * z 2 - e₂ * (d₁ - c₁) * z 2 + e₃ * ((d₁ - c₁) * z 1 - (d₂ - c₂) * z 0) := by
    intro z; rw [inner_crossR]; simp [rdet]; ring
  have hN : crossR !₂[e₁, e₂, e₃] !₂[d₁ - c₁, d₂ - c₂, 0] ≠ 0 := by
    intro h
    have := hv !₂[c₁, c₂, 0]
    rw [h, inner_zero_left] at this
    have e0 : (!₂[c₁, c₂, 0] : Space) 0 = c₁ := rfl
    have e1 : (!₂[c₁, c₂, 0] : Space) 1 = c₂ := rfl
    have e2 : (!₂[c₁, c₂, 0] : Space) 2 = 0 := rfl
    rw [e0, e1, e2] at this
    nlinarith [mul_pos he hD]
  rw [goldberg6I, image_hull]
  apply null_of_sides hN (c := e₃ * ((d₁ - c₁) * c₂ - (d₂ - c₂) * c₁))
  · intro z hz; refine hull_inner_le ?_ z hz
    rintro _ ⟨v, hv', rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hv'
    rw [hv]
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isoR_coord, negI] <;>
      nlinarith [mul_pos he hD, mul_pos he hC, mul_pos (mul_pos hb he) hc, mul_pos (mul_pos hb he) hd]
  · intro z hz; refine hull_inner_ge ?_ z hz
    intro v hv'
    simp only [mem_insert_iff, mem_singleton_iff] at hv'
    rw [hv]
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;>
      nlinarith [mul_pos he hD, mul_pos he hC, mul_pos (mul_pos hb he) hc, mul_pos (mul_pos hb he) hd]

theorem g6I_case1 (hb : 0 < b₁) (hc : 0 < c₂) (hd : 0 < d₂) (hC : 0 < (c₁ - b₁) * (d₂ - c₂) - c₂ * (d₁ - c₁))
    (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : 0 < e₃) (hcase : 0 ≤ b₁ * d₂ - c₁ * d₂ + c₂ * d₁) :
    FillsSpace (goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) := by
  set f₁ : Space := !₂[b₁ - c₁, -c₂, 0]
  set f₂ : Space := !₂[c₁ - d₁, c₂ - d₂, 0]
  set f₃ : Space := !₂[d₁, d₂, 0]
  set E : Space := !₂[e₁, e₂, e₃]
  set o : Space := !₂[b₁ / 2, 0, 0]
  have r12 : rdet f₁ f₂ E = e₃ * ((c₁ - b₁) * (d₂ - c₂) - c₂ * (d₁ - c₁)) := by simp [rdet, f₁, f₂, E]; ring
  have r13 : rdet f₁ f₃ E = e₃ * (b₁ * d₂ - c₁ * d₂ + c₂ * d₁) := by simp [rdet, f₁, f₃, E]; ring
  have r23 : rdet f₂ f₃ E = e₃ * (c₁ * d₂ - c₂ * d₁) := by simp [rdet, f₂, f₃, E]; ring
  have hcop : rdet f₁ f₂ f₃ = 0 := by simp [rdet, f₁, f₂, f₃]
  have h12 : 0 < rdet f₁ f₂ E := by rw [r12]; nlinarith [mul_pos he hC, mul_pos he hb, mul_pos hb hc]
  have h13 : 0 ≤ rdet f₁ f₃ E := by rw [r13]; nlinarith [mul_pos he hD, mul_pos hb hd, mul_pos he hb]
  have h23 : 0 ≤ rdet f₂ f₃ E := by rw [r23]; nlinarith [mul_pos he hD, mul_pos he hb]
  have h33 : 0 < rdet f₁ f₃ E + rdet f₂ f₃ E := by
    rw [r13, r23]; nlinarith [mul_pos he hD, mul_pos (mul_pos he hb) hd]
  set H := hexOf o h12 h13 h23 h33 hcop
  have hP : goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ = convexHull ℝ {hexPt f₁ f₂ f₃ E o (-1/2) (-1/2) (-1/2) 0, hexPt f₁ f₂ f₃ E o (1/2) (1/2) (1/2) 0, hexPt f₁ f₂ f₃ E o (-1/2) (1/2) (1/2) 0, hexPt f₁ f₂ f₃ E o (-1/2) (-1/2) (1/2) 0, hexPt f₁ f₂ f₃ E o (-1/2) (-1/2) (-1/2) 1, hexPt f₁ f₂ f₃ E o (1/2) (1/2) (1/2) 1, hexPt f₁ f₂ f₃ E o (-1/2) (1/2) (1/2) 1, hexPt f₁ f₂ f₃ E o (-1/2) (-1/2) (1/2) 1} := by
    rw [goldberg6I]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [hexPt, f₁, f₂, f₃, E, o] <;> ring)
  have hdet : rdet (H.b 0) (H.b 1) (H.b 2) = e₃ * b₁ * c₂ + e₃ * (c₁ * d₂ - c₂ * d₁) := by
    show rdet (f₁ + f₂) (f₂ + f₃) E = _
    simp [rdet, f₁, f₂, f₃, E]; ring
  have hρt : (2 : ℝ) • o + E = !₂[b₁ + e₁, e₂, e₃] := by
    ext i; fin_cases i <;> simp [o, E] <;> ring
  refine H.fillsSpace (m := 2) (by rw [hdet]; positivity)
    (by rw [goldberg6I]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    (by rw [goldberg6I]; exact convex_convexHull ℝ _)
    ![AffineIsometryEquiv.refl ℝ Space, isoR negI negI_ortho ((2 : ℝ) • o + E)] ?_ ?_ ?_
  · intro k
    fin_cases k
    · show AffineIsometryEquiv.refl ℝ Space '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ⊆ H.box
      rw [AffineIsometryEquiv.coe_refl, image_id, hP]
      apply convexHull_min _ (HexData.convex_box _)
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hexPt_corner_mem o h12 h13 h23 h33 hcop (by norm_num) (by norm_num)
    · show isoR negI negI_ortho ((2 : ℝ) • o + E) '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ⊆ H.box
      rw [hP, image_hull]
      apply convexHull_min _ (HexData.convex_box _)
      rintro _ ⟨v, hv, rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [negI_hexPt] <;>
        exact hexPt_corner_mem o h12 h13 h23 h33 hcop (by norm_num) (by norm_num)
  · have key : volume (isoR negI negI_ortho ((2 : ℝ) • o + E) '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ∩
        goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) = 0 := by
      rw [hρt]; exact quad_null1 hb hc hd hC hD he
    intro k k' hkk
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hkk
    · show volume (AffineIsometryEquiv.refl ℝ Space '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ∩
        isoR negI negI_ortho ((2 : ℝ) • o + E) '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) = 0
      rw [AffineIsometryEquiv.coe_refl, image_id, inter_comm]; exact key
    · show volume (isoR negI negI_ortho ((2 : ℝ) • o + E) '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ∩
        AffineIsometryEquiv.refl ℝ Space '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) = 0
      rw [AffineIsometryEquiv.coe_refl, image_id]; exact key
    · exact absurd rfl hkk
  · rw [hdet]
    exact quad_rho_volume _ hb hc hD he

theorem g6I_case2 (hb : 0 < b₁) (hc : 0 < c₂) (hd : 0 < d₂) (hC : 0 < (c₁ - b₁) * (d₂ - c₂) - c₂ * (d₁ - c₁))
    (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : 0 < e₃) (hcase : b₁ * d₂ - c₁ * d₂ + c₂ * d₁ ≤ 0) :
    FillsSpace (goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) := by
  set f₁ : Space := !₂[b₁, 0, 0]
  set f₂ : Space := !₂[c₁ - b₁, c₂, 0]
  set f₃ : Space := !₂[d₁, d₂, 0]
  set E : Space := !₂[e₁, e₂, e₃]
  set o : Space := !₂[(c₁ + d₁) / 2, (c₂ + d₂) / 2, 0]
  have r12 : rdet f₁ f₂ E = e₃ * b₁ * c₂ := by simp [rdet, f₁, f₂, E]; ring
  have r13 : rdet f₁ f₃ E = e₃ * b₁ * d₂ := by simp [rdet, f₁, f₃, E]; ring
  have r23 : rdet f₂ f₃ E = e₃ * ((c₁ - b₁) * d₂ - c₂ * d₁) := by simp [rdet, f₂, f₃, E]; ring
  have hcop : rdet f₁ f₂ f₃ = 0 := by simp [rdet, f₁, f₂, f₃]
  have h12 : 0 < rdet f₁ f₂ E := by rw [r12]; nlinarith [mul_pos he hC, mul_pos he hb, mul_pos hb hc]
  have h13 : 0 ≤ rdet f₁ f₃ E := by rw [r13]; nlinarith [mul_pos he hD, mul_pos hb hd, mul_pos he hb]
  have h23 : 0 ≤ rdet f₂ f₃ E := by rw [r23]; nlinarith [mul_pos he hD, mul_pos he hb]
  have h33 : 0 < rdet f₁ f₃ E + rdet f₂ f₃ E := by
    rw [r13, r23]; nlinarith [mul_pos he hD, mul_pos (mul_pos he hb) hd]
  set H := hexOf o h12 h13 h23 h33 hcop
  have hP : goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ = convexHull ℝ {hexPt f₁ f₂ f₃ E o (-1/2) (-1/2) (-1/2) 0, hexPt f₁ f₂ f₃ E o (1/2) (-1/2) (-1/2) 0, hexPt f₁ f₂ f₃ E o (1/2) (1/2) (-1/2) 0, hexPt f₁ f₂ f₃ E o (-1/2) (-1/2) (1/2) 0, hexPt f₁ f₂ f₃ E o (-1/2) (-1/2) (-1/2) 1, hexPt f₁ f₂ f₃ E o (1/2) (-1/2) (-1/2) 1, hexPt f₁ f₂ f₃ E o (1/2) (1/2) (-1/2) 1, hexPt f₁ f₂ f₃ E o (-1/2) (-1/2) (1/2) 1} := by
    rw [goldberg6I]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [hexPt, f₁, f₂, f₃, E, o] <;> ring)
  have hdet : rdet (H.b 0) (H.b 1) (H.b 2) = e₃ * b₁ * c₂ + e₃ * (c₁ * d₂ - c₂ * d₁) := by
    show rdet (f₁ + f₂) (f₂ + f₃) E = _
    simp [rdet, f₁, f₂, f₃, E]; ring
  have hρt : (2 : ℝ) • o + E = !₂[c₁ + d₁ + e₁, c₂ + d₂ + e₂, e₃] := by
    ext i; fin_cases i <;> simp [o, E] <;> ring
  refine H.fillsSpace (m := 2) (by rw [hdet]; positivity)
    (by rw [goldberg6I]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    (by rw [goldberg6I]; exact convex_convexHull ℝ _)
    ![AffineIsometryEquiv.refl ℝ Space, isoR negI negI_ortho ((2 : ℝ) • o + E)] ?_ ?_ ?_
  · intro k
    fin_cases k
    · show AffineIsometryEquiv.refl ℝ Space '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ⊆ H.box
      rw [AffineIsometryEquiv.coe_refl, image_id, hP]
      apply convexHull_min _ (HexData.convex_box _)
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hexPt_corner_mem o h12 h13 h23 h33 hcop (by norm_num) (by norm_num)
    · show isoR negI negI_ortho ((2 : ℝ) • o + E) '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ⊆ H.box
      rw [hP, image_hull]
      apply convexHull_min _ (HexData.convex_box _)
      rintro _ ⟨v, hv, rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [negI_hexPt] <;>
        exact hexPt_corner_mem o h12 h13 h23 h33 hcop (by norm_num) (by norm_num)
  · have key : volume (isoR negI negI_ortho ((2 : ℝ) • o + E) '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ∩
        goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) = 0 := by
      rw [hρt]; exact quad_null2 hb hc hd hC hD he
    intro k k' hkk
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hkk
    · show volume (AffineIsometryEquiv.refl ℝ Space '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ∩
        isoR negI negI_ortho ((2 : ℝ) • o + E) '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) = 0
      rw [AffineIsometryEquiv.coe_refl, image_id, inter_comm]; exact key
    · show volume (isoR negI negI_ortho ((2 : ℝ) • o + E) '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ ∩
        AffineIsometryEquiv.refl ℝ Space '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) = 0
      rw [AffineIsometryEquiv.coe_refl, image_id]; exact key
    · exact absurd rfl hkk
  · rw [hdet]
    exact quad_rho_volume _ hb hc hD he

/-- the reflection in the plane `z = 0` -/
def reflZ : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]

theorem reflZ_ortho : OrthoR reflZ := by
  simp only [OrthoR, reflZ]; norm_num

theorem g6I_reflect :
    isoR reflZ reflZ_ortho 0 '' goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ (-e₃) = goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ := by
  rw [goldberg6I, goldberg6I, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton]
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [isoR_coord, reflZ])

/-- **every member of Goldberg's 6-I fills space**: every prism over a convex quadrilateral (`b₁, c₂, d₂ > 0`, left
turns at `C` and `D`; `e₃ ≠ 0`) -/
theorem goldberg6I_fillsSpace (hb : 0 < b₁) (hc : 0 < c₂) (hd : 0 < d₂)
    (hC : 0 < (c₁ - b₁) * (d₂ - c₂) - c₂ * (d₁ - c₁)) (hD : 0 < c₁ * d₂ - c₂ * d₁) (he : e₃ ≠ 0) :
    FillsSpace (goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃) := by
  have pos : ∀ e : ℝ, 0 < e → FillsSpace (goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e) := fun e he' =>
    (le_total 0 (b₁ * d₂ - c₁ * d₂ + c₂ * d₁)).elim (g6I_case1 hb hc hd hC hD he') (g6I_case2 hb hc hd hC hD he')
  rcases he.lt_or_gt with h | h
  · have := fillsSpace_image (isoR reflZ reflZ_ortho 0) (pos (-e₃) (by linarith))
    rwa [g6I_reflect] at this
  · exact pos e₃ h

end Quad

end GoldbergRevisited
