module

public import GoldbergRevisited.FamilyIII
public import GoldbergRevisited.FamilyII  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron): every member tiles space

**Base member** `r = 1, s = 0`: one third of the unit cube, the pyramid with apex `E = (0, 0, 0)` over the face
`z = 1` (corners `E (0, 0, 0)`, `A (1, 1, 1)`, `B (1, 0, 1)`, `C (0, 0, 1)`, `D (0, 1, 1)`). Goldberg's construction
(1972, Table II): the rhombohedron cut into three pyramids from one 3-fold vertex to the three faces at the opposite
vertex. The three motions are the rotations by `0, 120, 240` degrees about the 3-fold axis `x = y = z` (cyclic
permutations of the coordinates; no translation). Period lattice `ℤ³`. Separating planes: the axes and the three
planes `x = y`, `y = z`, `x = z` through the 3-fold axis. Two tetrahedra (the square face cut along `x = y`), each
of volume `1/6`: `3 · 2 · 1/6 = 1`. Certificate `ivCert`, checked by `decide +kernel`.

**Family.** `goldberg5IV r s` is the image of the base member under the circulant map with columns `(r, s, s)`,
`(s, r, s)`, `(s, s, r)` (invertible when `r ≠ s` and `r + 2 s ≠ 0`); the cyclic permutation matrices commute with it
(`Mot.circOK`), and `Cert.tiles_conj_lattice` carries the tiling to every member, with the lattice spanned by the
rhombohedron edges (the route of `FamilyIII`).

**Negative control.** `ivPerturbed`: the apex moved to `(1/10, 0, 0)` (the three rotated copies then have three
different apexes): the separation check fails, the volume count still passes (each pyramid keeps height 1 over its
square), and `ivPerturbed.check = false`; `checks/NegControlFamilyIV.lean` claims `check = true` and is rejected.
-/

namespace GoldbergRevisited

open Set

/-- the corners of the base member: `E, A, B, C, D` -/
def ivCorners : List Q3 := [![0, 0, 0], ![1, 1, 1], ![1, 0, 1], ![0, 0, 1], ![0, 1, 1]]

/-- the three motions: rotations by `0, 120, 240` degrees about `x = y = z` -/
def ivMots : Fin 3 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩]

/-- the candidate normals: the axes and the three planes through the 3-fold axis -/
def ivNormals : List Q3 := [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, -1, 0], ![0, 1, -1], ![1, 0, -1]]

/-- **the certificate for the base member of 5-IV** -/
def ivCert : Cert where
  corners := ivCorners
  m := 3
  mot := ivMots
  basis := idBasis
  reach := 1
  normals := ivNormals
  tets := [(0, 1, 2, 3), (0, 1, 3, 4)]

/-- **the certificate checks** -/
theorem ivCert_check : ivCert.check = true := by decide +kernel

/-- the volume count: six tetrahedra of volume `1/6`, the covolume 1 of `ℤ³` -/
theorem ivCert_vol : ivCert.volQ = 1 ∧ ivCert.delta = 1 := by decide +kernel

/-- the linear parts of the three motions commute with every circulant map -/
theorem ivCert_circ : ∀ k, (ivCert.mot k).circOK = true := by decide +kernel

/-! ## Negative control -/

/-- the base member with the apex moved to `(1/10, 0, 0)` -/
def ivPerturbed : Cert :=
  { ivCert with corners := [![1 / 10, 0, 0], ![1, 1, 1], ![1, 0, 1], ![0, 0, 1], ![0, 1, 1]] }

/-- **negative control**: the perturbed copies overlap (the separation check fails); the volume count passes -/
theorem ivPerturbed_fails : ivPerturbed.sepOK = false ∧ ivPerturbed.volOK = true := by decide +kernel

theorem ivPerturbed_check_fails : ivPerturbed.check = false := by decide +kernel

/-! ## The family -/

theorem cornerSet_six (a b d e f g : Q3) :
    cornerSet [a, b, d, e, f, g] = {toSp a, toSp b, toSp d, toSp e, toSp f, toSp g} := by
  ext z
  simp only [cornerSet, List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨a, by simp⟩, ⟨b, by simp⟩, ⟨d, by simp⟩, ⟨e, by simp⟩, ⟨f, by simp⟩, ⟨g, by simp⟩]

/-- every member of 5-IV is the image of the base member under the circulant map -/
theorem ivMap_piece (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    iiiMap r s h1 h2 '' ivCert.piece = goldberg5IV r s := by
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg5IV]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, ivCert, ivCorners,
    cornerSet_five, image_insert_eq, image_singleton, iiiMap_toSp]
  congr 1 <;> [skip; congr 1] <;> [skip; skip; congr 1] <;> [skip; skip; skip; congr 1] <;>
    (congr 1; ext i; fin_cases i <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring)

/-- the linear parts of the three motions commute with the circulant map -/
theorem ivMap_comm (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) (k : Fin ivCert.m) (z : Space) :
    (ivCert.mot k).linR (iiiMap r s h1 h2 z) = iiiMap r s h1 h2 ((ivCert.mot k).linR z) := by
  rw [iiiMap, circE_apply, circE_apply]
  exact Mot.linR_circL _ (ivCert_circ k) _ _ z

/-- **every member of Goldberg's 5-IV tiles space** (`r ≠ s`, `r + 2 s ≠ 0`), with the explicit tiling: three
placed copies `g k` followed by the translations of the lattice spanned by the rhombohedron edges -/
theorem ivFamily_tiles_lattice (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    ∃ g : Fin 3 → Space ≃ᵃⁱ[ℝ] Space,
      IsTiling (goldberg5IV r s) (fun i : Fin 3 × (Fin 3 → ℤ) => (g i.1).trans
        (AffineIsometryEquiv.constVAdd ℝ Space
          ((i.2 0 : ℝ) • !₂[r, s, s] + (i.2 1 : ℝ) • !₂[s, r, s] + (i.2 2 : ℝ) • !₂[s, s, r]))) := by
  refine ⟨fun k => ivCert.conjMotion ivCert_check (iiiMap r s h1 h2) k 0, ?_⟩
  have h := Cert.tiles_conj_lattice ivCert_check (iiiMap r s h1 h2) (ivMap_comm r s h1 h2)
  rw [ivMap_piece] at h
  have hb : ∀ x : Fin 3 → ℤ, ∑ t, (x t : ℝ) • iiiMap r s h1 h2 (toSp (ivCert.basis t)) =
      (x 0 : ℝ) • !₂[r, s, s] + (x 1 : ℝ) • !₂[s, r, s] + (x 2 : ℝ) • !₂[s, s, r] := by
    intro x
    have e0 : ivCert.basis 0 = ![1, 0, 0] := rfl
    have e1 : ivCert.basis 1 = ![0, 1, 0] := rfl
    have e2 : ivCert.basis 2 = ![0, 0, 1] := rfl
    simp only [Fin.sum_univ_three, e0, e1, e2, iiiMap_toSp]
    ext i
    fin_cases i <;> simp
  simp only [hb] at h
  exact h

/-- **every member of Goldberg's 5-IV fills space** -/
theorem ivFamily_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg5IV r s) := by
  obtain ⟨g, hg⟩ := ivFamily_tiles_lattice r s h1 h2
  exact ⟨_, _, hg⟩

end GoldbergRevisited
