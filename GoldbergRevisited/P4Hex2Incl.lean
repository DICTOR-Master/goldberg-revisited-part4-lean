module

public import GoldbergRevisited.P4HexHalfFam

@[expose] public section

/-!
# 8-II, inclined: the prisms over the hexagons of the second family that lean along or across the glide axis

The tiling of the plane by a hexagon of the second family (`P4Hex2Fam.lean`) has the motions `id`, a glide reflection along
the first axis, a half-turn and their product, with linear parts `diag(1, 1)`, `diag(1, -1)`, `diag(-1, -1)`, `diag(-1, 1)`.
A right prism is symmetric in its middle plane, so each motion of the layer can be followed by the mirror in that plane
without changing the copy it gives. Choosing the third sign equal to the first, the linear parts are `diag(1, 1, 1)`,
`diag(1, -1, 1)`, `diag(-1, -1, -1)`, `diag(-1, 1, -1)`: they commute with the shear `(x, y, z) ↦ (x + c z, y, z)`, so the
sheared copies are isometric copies of the sheared prism, which therefore fills space (`goldberg8IIfam_imageX`). Choosing
it equal to the second sign gives the shear `(x, y, z) ↦ (x, y + c z, z)` (`goldberg8IIfam_imageY`). Written by
`scripts/gen_hex2incl.py`.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

noncomputable def shM (c d : ℝ) : Fin 3 → Fin 3 → ℝ := ![![1, 0, c], ![0, 1, d], ![0, 0, 1]]

theorem shM_inv (c d : ℝ) (z : Space) : matL (shM c d) (matL (shM (-c) (-d)) z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, shM]

/-- the shear `(x, y, z) ↦ (x + c z, y + d z, z)` -/
noncomputable def shE (c d : ℝ) : Space ≃ₗ[ℝ] Space :=
  LinearEquiv.ofLinear (matL (shM c d)) (matL (shM (-c) (-d))) (LinearMap.ext (shM_inv c d))
    (LinearMap.ext (by have h := shM_inv (-c) (-d); simpa using h))

theorem shE_apply (c d : ℝ) (z : Space) : shE c d z = !₂[z 0 + c * z 2, z 1 + d * z 2, z 2] := by
  show matL (shM c d) z = _
  ext i; fin_cases i <;> simp [matL_apply, shM]

theorem shE_fun (c d : ℝ) : (shE c d : Space → Space) = fun z => !₂[z 0 + c * z 2, z 1 + d * z 2, z 2] :=
  funext fun z => shE_apply c d z

/-- the mirror in the middle plane of the prism -/
noncomputable def zfl (H : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR ![![1, 0, 0], ![0, 1, 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, 0, H]

theorem zfl_apply (H : ℝ) (z : Space) : zfl H z = !₂[z 0, z 1, H - z 2] := by
  ext i; fin_cases i <;> simp [zfl, isoR_coord] <;> ring

theorem zfl_inv (H : ℝ) (z : Space) : zfl H (zfl H z) = z := by
  simp only [zfl_apply]; ext i; fin_cases i <;> simp

theorem zfl_P (V : Fin 6 → ℝ × ℝ) (H : ℝ) : zfl H '' Octahedra.hexPrism V H = Octahedra.hexPrism V H := by
  refine hexPrism_symm V H (zfl H).toAffineEquiv (zfl_inv H) (fun i => ⟨i, ?_⟩) (fun i => ⟨i, ?_⟩)
  · show zfl H _ = _
    rw [zfl_apply]; ext k; fin_cases k <;> simp
  · show zfl H _ = _
    rw [zfl_apply]; ext k; fin_cases k <;> simp

variable {a1 a2 b1 b2 p q H : ℝ}

/-! ## the shear `(x, y, z) ↦ (x + c z, y, z)`, along the glide axis -/

/-- the four motions of the layer, the third sign chosen to commute with the shear -/
noncomputable def h2sX (p q H : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![isoR ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, 0, 0],
    isoR ![![1, 0, 0], ![0, (-1), 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p, 0, 0],
    isoR ![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, q, H],
    isoR ![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p, -q, H]]

/-- the same motions carried by the shear -/
noncomputable def h2gX (p q H c : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![isoR ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0 + c * 0, 0, 0],
    isoR ![![1, 0, 0], ![0, (-1), 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p + c * 0, 0, 0],
    isoR ![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0 + c * H, q, H],
    isoR ![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p + c * H, -q, H]]

theorem h2sX_conj (c : ℝ) (k : Fin 4) (z : Space) : h2gX p q H c k (shE c 0 z) = shE c 0 (h2sX p q H k z) := by
  simp only [shE_apply]
  fin_cases k <;> ext i <;> fin_cases i <;> simp [h2gX, h2sX, isoR_coord] <;> ring

theorem h2sX_img0 : h2sX p q H 0 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q 0 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  rw [show (⇑(h2sX p q H 0) : Space → Space) = ⇑(h2cell p q 0) from funext fun z => by
    ext i; fin_cases i <;> simp [h2sX, h2cell, isoR_coord]]

theorem h2sX_img1 : h2sX p q H 1 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q 1 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  rw [show (⇑(h2sX p q H 1) : Space → Space) = ⇑(h2cell p q 1) from funext fun z => by
    ext i; fin_cases i <;> simp [h2sX, h2cell, isoR_coord]]

theorem h2sX_img2 : h2sX p q H 2 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q 2 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  rw [show (⇑(h2sX p q H 2) : Space → Space) = ⇑(h2cell p q 2) ∘ ⇑(zfl H) from funext fun z => by
    rw [Function.comp_apply, zfl_apply]; ext i; fin_cases i <;> simp [h2sX, h2cell, isoR_coord] <;> ring, Set.image_comp, zfl_P]

theorem h2sX_img3 : h2sX p q H 3 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q 3 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  rw [show (⇑(h2sX p q H 3) : Space → Space) = ⇑(h2cell p q 3) ∘ ⇑(zfl H) from funext fun z => by
    rw [Function.comp_apply, zfl_apply]; ext i; fin_cases i <;> simp [h2sX, h2cell, isoR_coord] <;> ring, Set.image_comp, zfl_P]

theorem h2sX_img (k : Fin 4) : h2sX p q H k '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q k '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  fin_cases k
  exacts [h2sX_img0, h2sX_img1, h2sX_img2, h2sX_img3]

/-- **8-II, inclined, every member (the shear `(x, y, z) ↦ (x + c z, y, z)`, along the glide axis)**: the image of the right prism of every height over every strictly convex hexagon of the second family fills space -/
theorem goldberg8IIfam_imageX (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : Octahedra.ConvexPos6 (Octahedra.hex2Pts a1 a2 b1 b2 p q)) (c : ℝ) :
    FillsSpace (shE c 0 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) := by
  have hc' := cp6_of_pos _ hc
  have hpq : (0 : ℝ) < p * q := by linarith [h2_fan_pos hc']
  have hb : rdet (h2b p q H 0) (h2b p q H 1) (h2b p q H 2) ≠ 0 := by
    rw [h2_rdet]; exact (mul_pos (mul_pos (by norm_num) hpq) hH).ne'
  have hU : (⋃ k, ⋃ x : Fin 3 → ℤ, latR (h2b p q H) x +ᵥ (h2sX p q H k).toAffineEquiv '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) = h2U a1 a2 b1 b2 p q H :=
    Set.iUnion_congr fun k => Set.iUnion_congr fun x => congrArg (fun S : Set Space => latR (h2b p q H) x +ᵥ S) (h2sX_img k)
  refine ⟨_, _, tiling_of_frame_open (shE c 0) hb (isCompact_hexPrism' _ H) (convex_convexHull ℝ _)
    ⟨_, subset_convexHull ℝ _ (Or.inl ⟨Octahedra.hex2Pts a1 a2 b1 b2 p q 0, by simp, rfl⟩)⟩ (fun k => (h2sX p q H k).toAffineEquiv) (h2gX p q H c)
    (fun k z => h2sX_conj c k z) ?_ ?_⟩
  · intro z hz
    rw [hU] at hz ⊢
    exact h2_open hH hc' z hz
  · calc ∑ k, volume ((h2sX p q H k).toAffineEquiv '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) = ∑ k, volume (h2cell p q k '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) :=
          Finset.sum_congr rfl (fun k _ => congrArg volume (h2sX_img k))
      _ ≤ _ := h2_vol hH hc'

/-! ## the shear `(x, y, z) ↦ (x, y + c z, z)`, across the glide axis -/

/-- the four motions of the layer, the third sign chosen to commute with the shear -/
noncomputable def h2sY (p q H : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![isoR ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, 0, 0],
    isoR ![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p, 0, H],
    isoR ![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, q, H],
    isoR ![![(-1), 0, 0], ![0, 1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p, -q, 0]]

/-- the same motions carried by the shear -/
noncomputable def h2gY (p q H c : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![isoR ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, 0 + c * 0, 0],
    isoR ![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p, 0 + c * H, H],
    isoR ![![(-1), 0, 0], ![0, (-1), 0], ![0, 0, (-1)]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, q + c * H, H],
    isoR ![![(-1), 0, 0], ![0, 1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p, -q + c * 0, 0]]

theorem h2sY_conj (c : ℝ) (k : Fin 4) (z : Space) : h2gY p q H c k (shE 0 c z) = shE 0 c (h2sY p q H k z) := by
  simp only [shE_apply]
  fin_cases k <;> ext i <;> fin_cases i <;> simp [h2gY, h2sY, isoR_coord] <;> ring

theorem h2sY_img0 : h2sY p q H 0 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q 0 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  rw [show (⇑(h2sY p q H 0) : Space → Space) = ⇑(h2cell p q 0) from funext fun z => by
    ext i; fin_cases i <;> simp [h2sY, h2cell, isoR_coord]]

theorem h2sY_img1 : h2sY p q H 1 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q 1 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  rw [show (⇑(h2sY p q H 1) : Space → Space) = ⇑(h2cell p q 1) ∘ ⇑(zfl H) from funext fun z => by
    rw [Function.comp_apply, zfl_apply]; ext i; fin_cases i <;> simp [h2sY, h2cell, isoR_coord] <;> ring, Set.image_comp, zfl_P]

theorem h2sY_img2 : h2sY p q H 2 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q 2 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  rw [show (⇑(h2sY p q H 2) : Space → Space) = ⇑(h2cell p q 2) ∘ ⇑(zfl H) from funext fun z => by
    rw [Function.comp_apply, zfl_apply]; ext i; fin_cases i <;> simp [h2sY, h2cell, isoR_coord] <;> ring, Set.image_comp, zfl_P]

theorem h2sY_img3 : h2sY p q H 3 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q 3 '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  rw [show (⇑(h2sY p q H 3) : Space → Space) = ⇑(h2cell p q 3) from funext fun z => by
    ext i; fin_cases i <;> simp [h2sY, h2cell, isoR_coord]]

theorem h2sY_img (k : Fin 4) : h2sY p q H k '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H = h2cell p q k '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H := by
  fin_cases k
  exacts [h2sY_img0, h2sY_img1, h2sY_img2, h2sY_img3]

/-- **8-II, inclined, every member (the shear `(x, y, z) ↦ (x, y + c z, z)`, across the glide axis)**: the image of the right prism of every height over every strictly convex hexagon of the second family fills space -/
theorem goldberg8IIfam_imageY (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : Octahedra.ConvexPos6 (Octahedra.hex2Pts a1 a2 b1 b2 p q)) (c : ℝ) :
    FillsSpace (shE 0 c '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) := by
  have hc' := cp6_of_pos _ hc
  have hpq : (0 : ℝ) < p * q := by linarith [h2_fan_pos hc']
  have hb : rdet (h2b p q H 0) (h2b p q H 1) (h2b p q H 2) ≠ 0 := by
    rw [h2_rdet]; exact (mul_pos (mul_pos (by norm_num) hpq) hH).ne'
  have hU : (⋃ k, ⋃ x : Fin 3 → ℤ, latR (h2b p q H) x +ᵥ (h2sY p q H k).toAffineEquiv '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) = h2U a1 a2 b1 b2 p q H :=
    Set.iUnion_congr fun k => Set.iUnion_congr fun x => congrArg (fun S : Set Space => latR (h2b p q H) x +ᵥ S) (h2sY_img k)
  refine ⟨_, _, tiling_of_frame_open (shE 0 c) hb (isCompact_hexPrism' _ H) (convex_convexHull ℝ _)
    ⟨_, subset_convexHull ℝ _ (Or.inl ⟨Octahedra.hex2Pts a1 a2 b1 b2 p q 0, by simp, rfl⟩)⟩ (fun k => (h2sY p q H k).toAffineEquiv) (h2gY p q H c)
    (fun k z => h2sY_conj c k z) ?_ ?_⟩
  · intro z hz
    rw [hU] at hz ⊢
    exact h2_open hH hc' z hz
  · calc ∑ k, volume ((h2sY p q H k).toAffineEquiv '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) = ∑ k, volume (h2cell p q k '' Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) :=
          Finset.sum_congr rfl (fun k _ => congrArg volume (h2sY_img k))
      _ ≤ _ := h2_vol hH hc'

end GoldbergRevisited
