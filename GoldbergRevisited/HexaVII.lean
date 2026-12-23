module

public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.FamilyIII
public import GoldbergRevisited.Statement
public import GoldbergRevisited.HexaII0  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-VII (ungulated quadrilateral prism, 1/6 of a rhombohedron): every member fills space

The trigonal rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at its 3-fold vertex `0` is halved by
the plane through its centre perpendicular to the 3-fold axis, and each half is cut into three by half-planes through
the axis and the edges at the 3-fold vertex (M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §4
and table p. 101, 6-VII, "1/6 of rhombohedron"; the part is a hexahedron only for half-planes through those edges,
study finding 6). Six parts fill the rhombohedron: the rotations about the axis and their products with the point
reflection in the centre.

**Base member** `r, s = 1, 0` (the unit cube), certificate `hviiCert` (`scripts/hexa_certs.py`: the study's
representative `r, s = 3, 1` carried back by the inverse circulant map), checked by `decide +kernel`; the motions are
cyclic permutation matrices and their negatives (`Mot.circOK`). **Family.** `goldberg6VII r s` is the image of the
base member under the circulant map with columns `(r, s, s)`, `(s, r, s)`, `(s, s, r)` (`iiiMap`, invertible for
`r ≠ s`, `r + 2 s ≠ 0`), which commutes with the motions; `Cert.tiles_conj` carries the tiling to every member.
-/

namespace GoldbergRevisited

open Set

/-- the corners -/
def hviiCorners : List Q3 := [![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1 / 2, 0], ![1 / 2, 1, 0], ![1, 1 / 4, 1 / 4], ![1 / 4, 1, 1 / 4], ![1 / 2, 1 / 2, 1 / 2]]

/-- the 6 placed copies -/
def hviiMots : Fin 6 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![0, 0, 0]⟩,
  ⟨![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![1, 1, 1]⟩,
  ⟨![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]], ![1, 1, 1]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]], ![1, 1, 1]⟩]

/-- the candidate normals -/
def hviiNormals : List Q3 :=
  [![0, 0, 1], ![1, 0, -1], ![0, 1, -1], ![0, 1, 0], ![2, -1, 2], ![1, 0, 0], ![1, -2, -2], ![2, 2, -1], ![1, 1, 1], ![1, -2, 1], ![1, 1, -2], ![2, -1, -1], ![1, -1, 0], ![1, -2, 7], ![7, 1, -2], ![2, -7, -1], ![2, -1, -7], ![1, 7, -2], ![7, -2, 1]]

/-- the period basis -/
def hviiBasis : Fin 3 → Q3 := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]

def hviiCert : Cert where
  corners := hviiCorners
  m := 6
  mot := hviiMots
  basis := hviiBasis
  reach := 1
  normals := hviiNormals
  tets := [(0, 1, 6, 4), (0, 2, 3, 5), (0, 3, 4, 6), (0, 3, 6, 7), (0, 3, 7, 5)]

/-- **the certificate checks** -/
theorem hviiCert_check : hviiCert.check = true := by decide +kernel

/-- the motions commute with the family map -/
theorem hviiCert_comm : ∀ k, (hviiCert.mot k).circOK = true := by decide +kernel

/-- every member of 6-VII is the image of the base member under the circulant map -/
theorem hviiMap_piece (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    iiiMap r s h1 h2 '' hviiCert.piece = goldberg6VII r s := by
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg6VII]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, hviiCert, hviiCorners,
    cornerSet_cons, cornerSet_nil, insert_empty_eq, image_insert_eq, image_singleton, iiiMap_toSp]
  repeat' first | apply insert_eq_of | apply singleton_eq_of | apply pt3_eq
  all_goals (push_cast; ring)

/-- **every member of Goldberg's 6-VII fills space** (`r ≠ s`, `r + 2 s ≠ 0`: for every nondegenerate trigonal rhombohedron,
its specified one-sixth piece) -/
theorem goldberg6VII_fillsSpace (r s : ℝ) (h1 : r ≠ s) (h2 : r + 2 * s ≠ 0) :
    FillsSpace (goldberg6VII r s) := by
  have h := Cert.tiles_conj hviiCert_check (iiiMap r s h1 h2) (fun k z => by
    rw [iiiMap, circE_apply, circE_apply]
    exact Mot.linR_circL _ (hviiCert_comm k) _ _ z)
  rw [hviiMap_piece] at h
  exact ⟨_, _, h⟩

end GoldbergRevisited
