module

public import GoldbergRevisited.Transfer
public import GoldbergRevisited.Statement
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.Cert  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 5-II-0 (trapezoidal pyramid): every member tiles space

**Base member** `p = q = s = 1`: corners `A (-1, 0, -1)`, `B (0, 1, 0)`, `C (1, 0, 1)`, `D (-1, 0, 3)`, `E (0, 1, 2)`.
Goldberg's construction (1972, Table II and p. 441): the piece `P`, its half-turn image `H P` about the line
`y = 0, z = 1` (`(x, y, z) ↦ (x, -y, 2 - z)`; `P ∪ H P` is the doubly truncated rhombic prism), and the images of both
under the screw `(x, y, z) ↦ (-x, -y, z + 2)` fill a rhombic parallelepiped with periods `(1, -1, 0)`, `(1, 1, 0)`,
`(0, 0, 4)` (four pieces of volume 2 per period of volume 8). Certificate `iiCert`, checked by `decide +kernel`.

**Family.** `goldberg5II0 p q s` is the image of the base member under the diagonal map `diag(p, q, s p)`. All four
motions have diagonal linear parts (`diag(1, ±1, ±1)` up to sign), which commute with every diagonal map, and
`Cert.tiles_conj_lattice` carries the tiling to every member: the copies are the four motions with translations
`(0, 0, 0)`, `(0, 0, 2 s p)`, `(0, 0, 2 s p)`, `(0, 0, 4 s p)`, followed by the lattice with basis `(p, -q, 0)`,
`(p, q, 0)`, `(0, 0, 4 s p)`.
-/

namespace GoldbergRevisited

open Set

/-- the corners of the base member `p = q = s = 1`: `A, B, C, D, E` -/
def iiCorners : List Q3 := [![-1, 0, -1], ![0, 1, 0], ![1, 0, 1], ![-1, 0, 3], ![0, 1, 2]]

/-- the four motions: identity, the half-turn `H`, the screw `S`, and `S H` -/
def iiMots : Fin 4 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![0, 0, 2]⟩,
  ⟨![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![0, 0, 2]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 4]⟩]

/-- the candidate normals: the three axes, the six face diagonals, and the four normals `(±1, ±2, ±1)` of the plane
`C A E` cutting the piece into two tetrahedra, and of its images -/
def iiNormals : List Q3 :=
  [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, -1, 0], ![1, 1, 0], ![1, 0, -1], ![1, 0, 1], ![0, 1, -1], ![0, 1, 1],
    ![1, 2, -1], ![1, -2, 1], ![1, 2, 1], ![1, -2, -1]]

/-- the period basis of the rhombic parallelepiped (positive determinant 8) -/
def iiBasis : Fin 3 → Q3 := ![![1, -1, 0], ![1, 1, 0], ![0, 0, 4]]

/-- **the certificate for the base member of 5-II-0** -/
def iiCert : Cert where
  corners := iiCorners
  m := 4
  mot := iiMots
  basis := iiBasis
  reach := 1
  normals := iiNormals
  tets := [(2, 0, 1, 4), (2, 0, 4, 3)]

/-- **the certificate checks** -/
theorem iiCert_check : iiCert.check = true := by decide +kernel

/-- the volume count: eight tetrahedra of volume 1 each, the covolume 8 of the period lattice -/
theorem iiCert_vol : iiCert.volQ = 8 ∧ iiCert.delta = 8 := by decide +kernel

/-- the four motions have diagonal matrices -/
theorem iiCert_diag : ∀ k, (iiCert.mot k).diagOK = true := by decide +kernel

/-! ## The family -/

/-- the diagonal map `diag(p, q, s p)` -/
noncomputable def iiMap (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) : Space ≃L[ℝ] Space :=
  diagE ![p, q, s * p] (by
    intro i
    fin_cases i
    · exact hp.ne'
    · exact hq.ne'
    · exact (mul_pos hs hp).ne')

theorem iiMap_toSp (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (a b d : ℚ) :
    iiMap p q s hp hq hs (toSp ![a, b, d]) = !₂[p * a, q * b, s * p * d] := by
  rw [iiMap, diagE_apply]
  ext i
  fin_cases i <;> simp [diagL_apply, toSp]

theorem cornerSet_five (a b d e f : Q3) :
    cornerSet [a, b, d, e, f] = {toSp a, toSp b, toSp d, toSp e, toSp f} := by
  ext z
  simp only [cornerSet, List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨a, by simp⟩, ⟨b, by simp⟩, ⟨d, by simp⟩, ⟨e, by simp⟩, ⟨f, by simp⟩]

/-- every member of 5-II-0 is the image of the base member under `diag(p, q, s p)` -/
theorem iiMap_piece (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    iiMap p q s hp hq hs '' iiCert.piece = goldberg5II0 p q s := by
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg5II0]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, iiCert, iiCorners,
    cornerSet_five, image_insert_eq, image_singleton, iiMap_toSp]
  norm_num
  rw [mul_comm (s * p) 3, mul_comm (s * p) 2]

/-- the linear parts of the four motions commute with `diag(p, q, s p)` -/
theorem iiMap_comm (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (k : Fin iiCert.m) (z : Space) :
    (iiCert.mot k).linR (iiMap p q s hp hq hs z) = iiMap p q s hp hq hs ((iiCert.mot k).linR z) := by
  rw [iiMap, diagE_apply, diagE_apply]
  exact Mot.linR_diagL _ (iiCert_diag k) _ z

/-- **every member of Goldberg's 5-II-0 tiles space** (`p, q, s > 0`), with the explicit tiling: four placed
copies `g k` followed by the translations of the lattice with basis `(p, -q, 0)`, `(p, q, 0)`, `(0, 0, 4 s p)` -/
theorem iiFamily_tiles_lattice (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    ∃ g : Fin 4 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5II0 p q s) (fun i : Fin 4 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[p, -q, 0] + (i.2 1 : ℝ) • !₂[p, q, 0] + (i.2 2 : ℝ) • !₂[0, 0, 4 * (s * p)]))) := by
  refine ⟨fun k => iiCert.conjMotion iiCert_check (iiMap p q s hp hq hs) k 0, ?_⟩
  have h := Cert.tiles_conj_lattice iiCert_check (iiMap p q s hp hq hs) (iiMap_comm p q s hp hq hs)
  rw [iiMap_piece] at h
  have hb : ∀ x : Fin 3 → ℤ, ∑ r, (x r : ℝ) • iiMap p q s hp hq hs (toSp (iiCert.basis r)) =
      (x 0 : ℝ) • !₂[p, -q, 0] + (x 1 : ℝ) • !₂[p, q, 0] + (x 2 : ℝ) • !₂[0, 0, 4 * (s * p)] := by
    intro x
    have e0 : iiCert.basis 0 = ![1, -1, 0] := rfl
    have e1 : iiCert.basis 1 = ![1, 1, 0] := rfl
    have e2 : iiCert.basis 2 = ![0, 0, 4] := rfl
    simp only [Fin.sum_univ_three, e0, e1, e2, iiMap_toSp]
    ext i
    fin_cases i <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring
  simp only [hb] at h
  exact h

/-- **every member of Goldberg's 5-II-0 tiles space by isometric copies** -/
theorem iiFamily_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg5II0 p q s) := by
  obtain ⟨g, hg⟩ := iiFamily_tiles_lattice p q s hp hq hs
  exact ⟨_, _, hg⟩

end GoldbergRevisited
