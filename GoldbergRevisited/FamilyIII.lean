module

public import GoldbergRevisited.FamilyII
public import GoldbergRevisited.Tiling  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 5-III (rhombic pyramid): every member tiles space

**Base member** `r = 1, s = 0`: the centre pyramid of the unit cube (corners `pyrCorners`). Goldberg's construction
(1972, Table II): the rhombohedron exploded from its centre into six face pyramids. The six motions are those of the
rhombohedron that fix its centre: the rotations by `0, 120, 240` degrees about the 3-fold axis `x = y = z`
(cyclic permutations of the coordinates) and the three half-turns `v ↦ (1, 1, 1) - P v` (`P` a transposition
matrix). Their matrices are permutation matrices and their negatives, so all row and column sums are equal
(`Mot.circOK`). Period lattice `ℤ³`. Certificate `iiiCert`, checked by `decide +kernel`. (The certificate
`pyrCert` of the same tiling uses quarter-turns about the coordinate axes instead; those do not commute with the
circulant maps, see `FamilyControls`.)

**Family.** `goldberg5III r s` is the image of the base member under the circulant map with columns `(r, s, s)`,
`(s, r, s)`, `(s, s, r)` (invertible when `r ≠ s` and `r + 2 s ≠ 0`), which commutes with the linear parts of the six
motions; `Cert.tiles_conj_lattice` carries the tiling to every member (the motions keep their orthogonal linear parts,
their translations and the lattice are carried through the circulant map), with the lattice spanned by the edges of
the trigonal rhombohedron.
-/

namespace GoldbergRevisited

open Set

/-- the six motions about the centre: rotations about `x = y = z` by `0, 120, 240` degrees, and three half-turns -/
def iiiMots : Fin 6 → Mot := ![
  aboutCentre ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
  aboutCentre ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]],
  aboutCentre ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]],
  aboutCentre ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]],
  aboutCentre ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]],
  aboutCentre ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]]

/-- **the certificate for the base member of 5-III** (Goldberg's motions) -/
def iiiCert : Cert where
  corners := pyrCorners
  m := 6
  mot := iiiMots
  basis := idBasis
  reach := 1
  normals := pyrNormals
  tets := [(0, 1, 2, 4), (0, 2, 3, 4)]

/-- **the certificate checks** -/
theorem iiiCert_check : iiiCert.check = true := by decide +kernel

/-- the linear parts of the six motions commute with every circulant map -/
theorem iiiCert_circ : ∀ k, (iiiCert.mot k).circOK = true := by decide +kernel

/-! ## The family -/

/-- the circulant map with columns `(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
noncomputable def iiiMap (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) : Space ≃L[ℝ] Space := circE r s h1 h2

theorem iiiMap_toSp (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (a b d : ℚ) :
    iiiMap r s h1 h2 (toSp ![a, b, d]) =
      !₂[r * a + s * b + s * d, s * a + r * b + s * d, s * a + s * b + r * d] := by
  rw [iiiMap, circE_apply]
  ext i
  fin_cases i <;> simp [circL_apply, toSp] <;> ring

/-- every member of 5-III is the image of the cube's centre pyramid under the circulant map -/
theorem iiiMap_piece (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    iiiMap r s h1 h2 '' iiiCert.piece = goldberg5III r s := by
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg5III]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, iiiCert, pyrCorners,
    cornerSet_five, image_insert_eq, image_singleton, iiiMap_toSp]
  -- the five corners agree coordinatewise
  congr 1 <;> [skip; congr 1] <;> [skip; skip; congr 1] <;> [skip; skip; skip; congr 1] <;>
    (congr 1; ext i; fin_cases i <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring)

/-- the linear parts of the six motions commute with the circulant map -/
theorem iiiMap_comm (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (k : Fin iiiCert.m) (z : Space) :
    (iiiCert.mot k).linR (iiiMap r s h1 h2 z) = iiiMap r s h1 h2 ((iiiCert.mot k).linR z) := by
  rw [iiiMap, circE_apply, circE_apply]
  exact Mot.linR_circL _ (iiiCert_circ k) _ _ z

/-- **every member of Goldberg's 5-III tiles space** (`r ≠ s`, `r + 2 s ≠ 0`), with the explicit tiling: six placed
copies `g k` followed by the translations of the lattice spanned by the rhombohedron edges `(r, s, s)`, `(s, r, s)`,
`(s, s, r)` -/
theorem iiiFamily_tiles_lattice (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    ∃ g : Fin 6 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5III r s) (fun i : Fin 6 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[r, s, s] + (i.2 1 : ℝ) • !₂[s, r, s] + (i.2 2 : ℝ) • !₂[s, s, r]))) := by
  refine ⟨fun k => iiiCert.conjMotion iiiCert_check (iiiMap r s h1 h2) k 0, ?_⟩
  have h := Cert.tiles_conj_lattice iiiCert_check (iiiMap r s h1 h2) (iiiMap_comm r s h1 h2)
  rw [iiiMap_piece] at h
  have hb : ∀ x : Fin 3 → ℤ, ∑ t, (x t : ℝ) • iiiMap r s h1 h2 (toSp (iiiCert.basis t)) =
      (x 0 : ℝ) • !₂[r, s, s] + (x 1 : ℝ) • !₂[s, r, s] + (x 2 : ℝ) • !₂[s, s, r] := by
    intro x
    have e0 : iiiCert.basis 0 = ![1, 0, 0] := rfl
    have e1 : iiiCert.basis 1 = ![0, 1, 0] := rfl
    have e2 : iiiCert.basis 2 = ![0, 0, 1] := rfl
    simp only [Fin.sum_univ_three, e0, e1, e2, iiiMap_toSp]
    ext i
    fin_cases i <;> simp
  simp only [hb] at h
  exact h

/-- **every member of Goldberg's 5-III tiles space by isometric copies** -/
theorem iiiFamily_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg5III r s) := by
  obtain ⟨g, hg⟩ := iiiFamily_tiles_lattice r s h1 h2
  exact ⟨_, _, hg⟩

/-- **the cube's centre pyramid is the member `r = 1, s = 0` of 5-III** -/
theorem iiiFamily_cube : goldberg5III 1 0 = cubePyramid := by
  rw [goldberg5III, cubePyramid]
  norm_num

end GoldbergRevisited
