# Goldberg Revisited Part IV: write GoldbergRevisited/P4Hex2Incl.lean (the inclined prisms of the second family that lean along
# or across the glide axis). With Claude (Anthropic).
PTS = "Octahedra.hex2Pts a1 a2 b1 b2 p q"
P = f"Octahedra.hexPrism ({PTS}) H"
ORT = "(by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp)"
def M(e): return f"![![{e[0]}, 0, 0], ![0, {e[1]}, 0], ![0, 0, {e[2]}]]"
HEAD = f'''module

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
noncomputable def zfl (H : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR {M((1, 1, '(-1)'))} {ORT} !₂[0, 0, H]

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

variable {{a1 a2 b1 b2 p q H : ℝ}}
'''
CASE = '''
/-! ## the shear @DESC -/

/-- the four motions of the layer, the third sign chosen to commute with the shear -/
noncomputable def h2s@K (p q H : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![@S0,
    @S1,
    @S2,
    @S3]

/-- the same motions carried by the shear -/
noncomputable def h2g@K (p q H c : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![@G0,
    @G1,
    @G2,
    @G3]

theorem h2s@K_conj (c : ℝ) (k : Fin 4) (z : Space) : h2g@K p q H c k (shE @CD z) = shE @CD (h2s@K p q H k z) := by
  simp only [shE_apply]
  fin_cases k <;> ext i <;> fin_cases i <;> simp [h2g@K, h2s@K, isoR_coord] <;> ring

@IMGS
theorem h2s@K_img (k : Fin 4) : h2s@K p q H k '' @P = h2cell p q k '' @P := by
  fin_cases k
  exacts [h2s@K_img0, h2s@K_img1, h2s@K_img2, h2s@K_img3]

/-- **8-II, inclined, every member (the shear @DESC)**: the image of the right prism of every height over every strictly convex hexagon of the second family fills space -/
theorem goldberg8IIfam_image@K (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : Octahedra.ConvexPos6 (@PTS)) (c : ℝ) :
    FillsSpace (shE @CD '' @P) := by
  have hc' := cp6_of_pos _ hc
  have hpq : (0 : ℝ) < p * q := by linarith [h2_fan_pos hc']
  have hb : rdet (h2b p q H 0) (h2b p q H 1) (h2b p q H 2) ≠ 0 := by
    rw [h2_rdet]; exact (mul_pos (mul_pos (by norm_num) hpq) hH).ne'
  have hU : (⋃ k, ⋃ x : Fin 3 → ℤ, latR (h2b p q H) x +ᵥ (h2s@K p q H k).toAffineEquiv '' @P) = h2U a1 a2 b1 b2 p q H :=
    Set.iUnion_congr fun k => Set.iUnion_congr fun x => congrArg (fun S : Set Space => latR (h2b p q H) x +ᵥ S) (h2s@K_img k)
  refine ⟨_, _, tiling_of_frame_open (shE @CD) hb (isCompact_hexPrism' _ H) (convex_convexHull ℝ _)
    ⟨_, subset_convexHull ℝ _ (Or.inl ⟨@PTS 0, by simp, rfl⟩)⟩ (fun k => (h2s@K p q H k).toAffineEquiv) (h2g@K p q H c)
    (fun k z => h2s@K_conj c k z) ?_ ?_⟩
  · intro z hz
    rw [hU] at hz ⊢
    exact h2_open hH hc' z hz
  · calc ∑ k, volume ((h2s@K p q H k).toAffineEquiv '' @P) = ∑ k, volume (h2cell p q k '' @P) :=
          Finset.sum_congr rfl (fun k _ => congrArg volume (h2s@K_img k))
      _ ≤ _ := h2_vol hH hc'
'''
def iso(e, t): return f"isoR {M(e)} {ORT} !₂[{t[0]}, {t[1]}, {t[2]}]"
def case(K, desc, e3, cd, shear):
    e1 = [1, 1, -1, -1]; e2 = [1, -1, -1, 1]; c1 = ['0', 'p', '0', 'p']; c2 = ['0', '0', 'q', '-q']
    s = CASE
    imgs = ''
    for k in range(4):
        e = (e1[k], e2[k], e3[k]); t3 = '0' if e3[k] == 1 else 'H'
        s = s.replace(f'@S{k}', iso(e, (c1[k], c2[k], t3)))
        tg = (f'{c1[k]} + c * {t3}', c2[k], t3) if shear == 'x' else (c1[k], f'{c2[k]} + c * {t3}', t3)
        s = s.replace(f'@G{k}', iso(e, tg))
        if e3[k] == 1:
            imgs += f'''theorem h2s@K_img{k} : h2s@K p q H {k} '' @P = h2cell p q {k} '' @P := by
  rw [show (⇑(h2s@K p q H {k}) : Space → Space) = ⇑(h2cell p q {k}) from funext fun z => by
    ext i; fin_cases i <;> simp [h2s@K, h2cell, isoR_coord]]

'''
        else:
            imgs += f'''theorem h2s@K_img{k} : h2s@K p q H {k} '' @P = h2cell p q {k} '' @P := by
  rw [show (⇑(h2s@K p q H {k}) : Space → Space) = ⇑(h2cell p q {k}) ∘ ⇑(zfl H) from funext fun z => by
    rw [Function.comp_apply, zfl_apply]; ext i; fin_cases i <;> simp [h2s@K, h2cell, isoR_coord] <;> ring, Set.image_comp, zfl_P]

'''
    s = s.replace('@IMGS', imgs.rstrip('\n') + '\n')
    return s.replace('@K', K).replace('@DESC', desc).replace('@CD', cd).replace('@PTS', PTS).replace('@P', P)
out = HEAD + case('X', '`(x, y, z) ↦ (x + c z, y, z)`, along the glide axis', [1, 1, -1, -1], 'c 0', 'x') \
           + case('Y', '`(x, y, z) ↦ (x, y + c z, z)`, across the glide axis', [1, -1, -1, 1], '0 c', 'y') + '\nend GoldbergRevisited\n'
open('P4Hex2Incl.lean', 'w').write(out.replace("'(-1)'", "(-1)").replace('0, -1]', '0, (-1)]').replace('![-1,', '![(-1),').replace('![0, -1,', '![0, (-1),'))
