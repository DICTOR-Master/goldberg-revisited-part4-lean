module

public import GoldbergRevisited.HexaClam
public import GoldbergRevisited.PentaColumns
public import GoldbergRevisited.HexaWedge  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-XV (half of 5-XII): every member fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §8: the pentahedron 5-XII (Part I, which fills
space for every member) is cut through its 2-fold axis Y-Y by the plane that meets the line of `CF` at height
`ζ > 2a + h` (it cuts `AD` only); the half-turn about Y-Y (`refl30` with translation `(0, 0, 3a + h)`) exchanges the
halves (`fillsSpace_half`).

The clipping is done in the equilateral-prism frame `(u, v, z) ↦ (u + v/2, √3/2 · v, z)` (`prismE`), where all
corners are rational in `a, h, ζ`: the cut is `κ (u - v) + z = (3a + h)/2`, `κ = ζ - (3a + h)/2`, and in space it is
`⟪(κ, -√3 κ, 1), ·⟫ = (3a + h)/2`. Of the nine crossing points, five are corners of the piece and four are on
segments between corners on the cut (weights `2h/(2ζ - a + h)`, `(2ζ - a - h)/(2ζ - a + h)`, or `1/2, 1/2`).
-/

namespace GoldbergRevisited

open Set

/-- the equilateral-prism frame `(u, v, z) ↦ (u + v/2, √3/2 · v, z)` -/
noncomputable def prismF : Space →ₗ[ℝ] Space := colMap !₂[1, 0, 0] !₂[1 / 2, √3 / 2, 0] !₂[0, 0, 1]

theorem prismF_det : LinearMap.det prismF ≠ 0 := by
  rw [prismF, det_colMap]; simp [rdet]

noncomputable def prismE : Space ≃L[ℝ] Space :=
  (LinearMap.equivOfDetNeZero prismF prismF_det).toContinuousLinearEquiv

theorem prismE_apply (z : Space) : prismE z = !₂[z 0 + z 1 / 2, √3 / 2 * z 1, z 2] := by
  show prismF z = _
  ext i; fin_cases i <;> simp [prismF, colMap_apply] <;> ring

theorem prismE_hull (S : Set Space) : prismE '' convexHull ℝ S = convexHull ℝ (prismE '' S) := by
  rw [← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap, LinearMap.image_convexHull]

set_option maxHeartbeats 4000000 in
/-- **every member of Goldberg's 6-XV fills space** (`a, h > 0`, `ζ > 2a + h`) -/
theorem goldberg6XV_fillsSpace {a h ζ : ℝ} (ha : 0 < a) (hh : 0 < h) (hζ : 2 * a + h < ζ) :
    FillsSpace (goldberg6XV a h ζ) := by
  have h3 := sqrt3_mul_self
  set κ := ζ - (3 * a + h) / 2 with hκ
  set c := (3 * a + h) / 2 with hc
  have hD1 : 0 < 2 * ζ - a - h := by linarith
  have hD2 : 0 < 2 * ζ - a + h := by linarith
  have hD3 : 0 < 2 * ζ - 4 * a - h := by linarith
  have e1 : 2 * ζ - a - h ≠ 0 := hD1.ne'
  have e2 : -a + h + 2 * ζ ≠ 0 := by linarith
  have e3 : 4 * a + h - 2 * ζ ≠ 0 := by linarith
  have e4 : a + h - 2 * ζ ≠ 0 := by linarith
  have e5 : ζ * 2 - a - h ≠ 0 := by linarith
  have e6 : ζ * 2 - a * 4 - h ≠ 0 := by linarith
  have e7 : a * 4 + h - ζ * 2 ≠ 0 := by linarith
  have e8 : ζ * 2 - a + h ≠ 0 := by linarith
  have e9 : 2 * ζ - 4 * a - h ≠ 0 := by linarith
  have e10 : 2 * ζ - a + h ≠ 0 := by linarith
  have e11 : a + h - ζ * 2 ≠ 0 := by linarith
  have e12 : -a + h + ζ * 2 ≠ 0 := by linarith
  have e13 : h - a + ζ * 2 ≠ 0 := by linarith
  have e14 : a * 4 - ζ * 2 + h ≠ 0 := by linarith
  have e15 : -(a * 4) + ζ * 2 - h ≠ 0 := by linarith
  have e16 : a * 4 + h - 2 * ζ ≠ 0 := by linarith
  have e17 : -a - h + ζ * 2 ≠ 0 := by linarith
  have e18 : -(a * 4) - h + ζ * 2 ≠ 0 := by linarith
  have h3sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- prism-frame corners
  set A : Space := !₂[0, 0, 0]; set D : Space := !₂[1, 0, a]; set C' : Space := !₂[0, 1, 2 * a]
  set D' : Space := !₂[0, 0, 3 * a + h]; set E' : Space := !₂[1, 0, a + h]; set F' : Space := !₂[0, 1, 2 * a + h]
  set m := (3 * a + h) / (2 * ζ - a - h)
  set P2 : Space := !₂[0, 0, (3 * a + h) / 2]
  set P5 : Space := !₂[0, m, m * (2 * ζ - 2 * a - h)]
  set P6 : Space := !₂[m, 0, a * m]
  set P7 : Space := !₂[(2 * a - ζ) / (4 * a + h - 2 * ζ), (2 * a + h - ζ) / (4 * a + h - 2 * ζ),
    a * (6 * a + 2 * h - 3 * ζ) / (4 * a + h - 2 * ζ)]
  set P8 : Space := !₂[(2 * a + h - ζ) / (4 * a + h - 2 * ζ), (2 * a - ζ) / (4 * a + h - 2 * ζ),
    (a * (3 * a + h - ζ) + (a + h) * (3 * a + h - 2 * ζ)) / (4 * a + h - 2 * ζ)]
  set Q₀ := convexHull ℝ ({A, C', F'} ∪ {D, D', E'})
  set P₀ := convexHull ℝ {A, P2, C', F', P5, P6, P7, P8}
  have hQeq : goldberg5XII a h = prismE '' Q₀ := by
    rw [prismE_hull, goldberg5XII]
    congr 1
    simp only [image_union, image_insert_eq, image_singleton, prismE_apply]
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    have q1 : (!₂[A 0 + A 1 / 2, √3 / 2 * A 1, A 2] : Space) = !₂[0, 0, 0] := by simp [A]
    have q2 : (!₂[D 0 + D 1 / 2, √3 / 2 * D 1, D 2] : Space) = !₂[1, 0, a] := by simp [D]
    have q3 : (!₂[C' 0 + C' 1 / 2, √3 / 2 * C' 1, C' 2] : Space) = !₂[1 / 2, √3 / 2, 2 * a] := by simp [C']
    have q4 : (!₂[D' 0 + D' 1 / 2, √3 / 2 * D' 1, D' 2] : Space) = !₂[0, 0, 3 * a + h] := by simp [D']
    have q5 : (!₂[E' 0 + E' 1 / 2, √3 / 2 * E' 1, E' 2] : Space) = !₂[1, 0, a + h] := by simp [E']
    have q6 : (!₂[F' 0 + F' 1 / 2, √3 / 2 * F' 1, F' 2] : Space) = !₂[1 / 2, √3 / 2, 2 * a + h] := by simp [F']
    rw [q1, q2, q3, q4, q5, q6]
    tauto
  have hPeq : goldberg6XV a h ζ = prismE '' P₀ := by
    rw [prismE_hull, goldberg6XV]
    congr 1
    simp only [image_insert_eq, image_singleton, prismE_apply]
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [A, P2, C', F', P5, P6, P7, P8, m] <;> ring)
  set N : Space := !₂[κ, -(√3 * κ), 1]
  set n₀ : Space := !₂[κ, -κ, 1]
  have key : ∀ w, inner ℝ N (prismE w) = inner ℝ n₀ w := by
    intro w; rw [prismE_apply, inner3, inner3]; simp [N, n₀]
    ring_nf; simp only [h3sq]; ring
  have f₀ : ∀ w : Space, inner ℝ n₀ w = κ * w 0 - κ * w 1 + w 2 := by intro w; rw [inner3]; simp [n₀]; ring
  have hf := isLinearMap_inner n₀
  have hQv : Convex ℝ Q₀ := convex_convexHull ℝ _
  have hPv : Convex ℝ P₀ := convex_convexHull ℝ _
  have qm : ∀ v ∈ ({A, C', F', D, D', E'} : Set Space), v ∈ Q₀ := by
    intro v hv; apply subset_convexHull; simp only [mem_insert_iff, mem_singleton_iff] at hv
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have pm : ∀ v ∈ ({A, P2, C', F', P5, P6, P7, P8} : Set Space), v ∈ P₀ := fun v hv => subset_convexHull ℝ _ hv
  have fA : inner ℝ n₀ A = 0 := by rw [f₀]; simp [A]
  have fC : inner ℝ n₀ C' = 2 * a - κ := by rw [f₀]; simp [C']; ring
  have fF : inner ℝ n₀ F' = 2 * a + h - κ := by rw [f₀]; simp [F']; ring
  have fD : inner ℝ n₀ D = κ + a := by rw [f₀]; simp [D]
  have fD' : inner ℝ n₀ D' = 3 * a + h := by rw [f₀]; simp [D']
  have fE : inner ℝ n₀ E' = κ + a + h := by rw [f₀]; simp [E']; ring
  have fP2 : inner ℝ n₀ P2 = c := by rw [f₀]; simp [P2, c]
  have fP5 : inner ℝ n₀ P5 = c := by rw [f₀]; simp [P5, m, κ, c]; field_simp; ring
  have fP6 : inner ℝ n₀ P6 = c := by rw [f₀]; simp [P6, m, κ, c]; field_simp; ring
  have fP7 : inner ℝ n₀ P7 = c := by rw [f₀]; simp [P7, κ, c]; field_simp; ring
  have fP8 : inner ℝ n₀ P8 = c := by rw [f₀]; simp [P8, κ, c]; field_simp; ring
  -- the clipping in the prism frame
  have hP₀Q₀ : P₀ ⊆ Q₀ := by
    refine convexHull_min ?_ hQv
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact qm _ (by simp)
    · have := hQv (qm A (by simp)) (qm D' (by simp)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [P2, A, D'] <;> ring
    · exact qm _ (by simp)
    · exact qm _ (by simp)
    · have := hQv (qm F' (by simp)) (qm D' (by simp))
        (by rw [div_nonneg_iff]; left; constructor <;> linarith : (0 : ℝ) ≤ (3 * a + h) / (2 * ζ - a - h))
        (by rw [div_nonneg_iff]; left; constructor <;> linarith : (0 : ℝ) ≤ 2 * (ζ - 2 * a - h) / (2 * ζ - a - h))
        (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [P5, F', D', m] <;> field_simp <;> ring
    · have := hQv (qm A (by simp)) (qm D (by simp))
        (by rw [div_nonneg_iff]; left; constructor <;> linarith : (0 : ℝ) ≤ 2 * (ζ - 2 * a - h) / (2 * ζ - a - h))
        (by rw [div_nonneg_iff]; left; constructor <;> linarith : (0 : ℝ) ≤ (3 * a + h) / (2 * ζ - a - h))
        (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [P6, A, D, m] <;> field_simp <;> ring
    · have := hQv (qm C' (by simp)) (qm D (by simp))
        (by rw [div_nonneg_iff]; right; constructor <;> linarith : (0 : ℝ) ≤ (2 * a + h - ζ) / (4 * a + h - 2 * ζ))
        (by rw [div_nonneg_iff]; right; constructor <;> linarith : (0 : ℝ) ≤ (2 * a - ζ) / (4 * a + h - 2 * ζ))
        (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [P7, C', D] <;> field_simp <;> ring
    · have := hQv (qm F' (by simp)) (qm E' (by simp))
        (by rw [div_nonneg_iff]; right; constructor <;> linarith : (0 : ℝ) ≤ (2 * a - ζ) / (4 * a + h - 2 * ζ))
        (by rw [div_nonneg_iff]; right; constructor <;> linarith : (0 : ℝ) ≤ (2 * a + h - ζ) / (4 * a + h - 2 * ζ))
        (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [P8, F', E'] <;> field_simp <;> ring
  have hP₀f : ∀ w ∈ P₀, inner ℝ n₀ w ≤ c := by
    intro w hw
    refine hull_inner_le ?_ w hw
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fA]; simp only [c]; linarith
    · rw [fP2]
    · rw [fC]; simp only [κ, c]; linarith
    · rw [fF]; simp only [κ, c]; linarith
    · rw [fP5]
    · rw [fP6]
    · rw [fP7]
    · rw [fP8]
  have hclip₀ : Q₀ ∩ {w | inner ℝ n₀ w ≤ c} ⊆ P₀ := by
    have pX : ∀ {V : Space}, V ∈ P₀ →
        (2 * h / (2 * ζ - a + h)) • P2 + ((2 * ζ - a - h) / (2 * ζ - a + h)) • V ∈ P₀ := fun hV =>
      hPv (pm P2 (by simp)) hV (by positivity) (by positivity) (by field_simp; ring)
    have pM : (1 / 2 : ℝ) • P7 + (1 / 2 : ℝ) • P8 ∈ P₀ :=
      hPv (pm P7 (by simp)) (pm P8 (by simp)) (by norm_num) (by norm_num) (by norm_num)
    refine clip_subset hf hPv ?_ ?_ ?_
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨pm _ (by simp), by rw [fA]; simp only [c]; linarith⟩
      · exact ⟨pm _ (by simp), by rw [fC]; simp only [κ, c]; linarith⟩
      · exact ⟨pm _ (by simp), by rw [fF]; simp only [κ, c]; linarith⟩
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · rw [fD]; simp only [κ, c]; linarith
      · rw [fD']; simp only [c]; linarith
      · rw [fE]; simp only [κ, c]; linarith
    · intro s hs u hu
      simp only [mem_insert_iff, mem_singleton_iff] at hs hu
      rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
      · rw [cross_eq_of hf (by rw [fA, fD]; simp only [κ]; linarith) m
          (by ext j; fin_cases j <;> simp [P6, A, D, m] <;> ring) fP6]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fA, fD']; linarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [P2, A, D'] <;> ring) fP2]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (s := A) (t := E')
          (y := (2 * h / (2 * ζ - a + h)) • P2 + ((2 * ζ - a - h) / (2 * ζ - a + h)) • P6)
          (by rw [fA, fE]; simp only [κ]; linarith) ((3 * a + h) / (2 * ζ - a + h))
          (by ext j; fin_cases j <;> simp [P2, P6, A, E', m] <;> field_simp <;> ring)
          (by rw [f₀]; simp [P2, P6, m, κ, c]; field_simp; ring)]
        exact pX (pm _ (by simp))
      · rw [cross_eq_of hf (by rw [fC, fD]; linarith) ((2 * a - ζ) / (4 * a + h - 2 * ζ))
          (by ext j; fin_cases j <;> simp [P7, C', D] <;> field_simp <;> ring) fP7]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (s := C') (t := D')
          (y := (2 * h / (2 * ζ - a + h)) • P2 + ((2 * ζ - a - h) / (2 * ζ - a + h)) • P5)
          (by rw [fC, fD']; simp only [κ]; linarith) (2 * (ζ - 2 * a) / (2 * ζ - a + h))
          (by ext j; fin_cases j <;> simp [P2, P5, C', D', m] <;> field_simp <;> ring)
          (by rw [f₀]; simp [P2, P5, m, κ, c]; field_simp; ring)]
        exact pX (pm _ (by simp))
      · rw [cross_eq_of hf (s := C') (t := E') (y := (1 / 2 : ℝ) • P7 + (1 / 2 : ℝ) • P8)
          (by rw [fC, fE]; linarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [P7, P8, C', E'] <;> field_simp <;> ring)
          (by rw [f₀]; simp [P7, P8, κ, c]; field_simp; ring)]
        exact pM
      · rw [cross_eq_of hf (s := F') (t := D) (y := (1 / 2 : ℝ) • P7 + (1 / 2 : ℝ) • P8)
          (by rw [fF, fD]; simp only [κ]; linarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [P7, P8, F', D] <;> field_simp <;> ring)
          (by rw [f₀]; simp [P7, P8, κ, c]; field_simp; ring)]
        exact pM
      · rw [cross_eq_of hf (by rw [fF, fD']; simp only [κ]; linarith) (2 * (2 * a + h - ζ) / (a + h - 2 * ζ))
          (by ext j; fin_cases j <;> simp [P5, F', D', m] <;> field_simp <;> ring) fP5]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fF, fE]; linarith) ((2 * a + h - ζ) / (4 * a + h - 2 * ζ))
          (by ext j; fin_cases j <;> simp [P8, F', E'] <;> field_simp <;> ring) fP8]
        exact pm _ (by simp)
  -- the half-turn about Y-Y
  set σ := isoR refl30 refl30_ortho !₂[0, 0, 3 * a + h]
  have σc : ∀ z : Space, σ z = !₂[z 0 / 2 + √3 / 2 * z 1, √3 / 2 * z 0 - z 1 / 2, 3 * a + h - z 2] := by
    intro z; ext j; fin_cases j <;> simp [σ, isoR_coord, refl30] <;> ring
  refine fillsSpace_half (g5XII_fillsSpace a h ha.le hh.le (by linarith))
    (by rw [goldberg6XV]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _) σ (N := N)
    (by intro h0; have := congrArg (fun z : Space => z 2) h0; simp [N] at this) c ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hPeq, hQeq]; exact image_mono hP₀Q₀
  · rw [goldberg5XII, image_hull]
    congr 1
    simp only [image_insert_eq, image_singleton]
    have s1 : σ !₂[0, 0, 0] = !₂[0, 0, 3 * a + h] := by rw [σc]; ext j; fin_cases j <;> simp
    have s2 : σ !₂[1, 0, a] = !₂[1 / 2, √3 / 2, 2 * a + h] := by rw [σc]; ext j; fin_cases j <;> simp <;> ring
    have s3 : σ !₂[1 / 2, √3 / 2, 2 * a] = !₂[1, 0, a + h] := by
      rw [σc]; ext j; fin_cases j <;> simp <;> ring_nf <;> (try simp only [h3sq]) <;> ring_nf
    have s4 : σ !₂[0, 0, 3 * a + h] = !₂[0, 0, 0] := by rw [σc]; ext j; fin_cases j <;> simp
    have s5 : σ !₂[1, 0, a + h] = !₂[1 / 2, √3 / 2, 2 * a] := by rw [σc]; ext j; fin_cases j <;> simp <;> ring
    have s6 : σ !₂[1 / 2, √3 / 2, 2 * a + h] = !₂[1, 0, a] := by
      rw [σc]; ext j; fin_cases j <;> simp <;> ring_nf <;> (try simp only [h3sq]) <;> ring_nf
    rw [s1, s2, s3, s4, s5, s6]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · intro z
    rw [σc, σc]
    ext j; fin_cases j <;> simp <;> ring_nf <;> simp only [h3sq] <;> ring
  · intro z
    rw [σc, inner3, inner3]
    simp [N, c]
    ring_nf; simp only [h3sq]; ring
  · rw [hPeq]
    rintro _ ⟨w, hw, rfl⟩
    rw [key]; exact hP₀f w hw
  · rintro z ⟨hzQ, hzc⟩
    rw [hQeq] at hzQ
    obtain ⟨w, hw, rfl⟩ := hzQ
    simp only [mem_ofPred_eq, key] at hzc
    rw [hPeq]
    exact ⟨w, hclip₀ ⟨hw, hzc⟩, rfl⟩

end GoldbergRevisited
