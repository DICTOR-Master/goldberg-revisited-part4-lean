module

public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.FamilyII
public import GoldbergRevisited.Statement
public import GoldbergRevisited.HexaColumn  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-II-0 (truncated rhombic prism, 11 edges): every member fills space

The right prism over the rhombus `(±p, 0)`, `(0, ±q)` between the planes `z = s x` and `z = 2 s p - s x` (M. Goldberg,
On the space-filling hexahedra, Geom. Dedicata 6 (1977) §3 and table p. 100, 6-II-0, "1/2 of rhombic prism"): seven
corners, the lateral edge at `(p, 0)` of length zero. The piece and its image under the screw `(x, y, z) ↦ (-x, -y,
z + 2 s p)` fill the rhombic prism with parallel ends `z = s x`, `z = s x + 4 s p`, which fills space by translations.

**Base member** `p = q = s = 1`, certificate `hii_0Cert` (`scripts/hexa_certs.py`: the study's representative
`p, q, s = 2, 1, 1/4` carried to the base member by `diag(1/2, 1, 2)`), checked by `decide +kernel`; both motions have
diagonal matrices. **Family.** `goldberg6II0 p q s` is the image of the base member under `diag(p, q, s p)` (the map
`iiMap` of 5-II-0), which commutes with the motions; `Cert.tiles_conj` carries the tiling to every member
(`p, q, s > 0`).
-/

namespace GoldbergRevisited

open Set

/-- the corners -/
def hii_0Corners : List Q3 := [![-1, 0, -1], ![0, 1, 0], ![1, 0, 1], ![0, -1, 0], ![-1, 0, 3], ![0, 1, 2], ![0, -1, 2]]

/-- the 2 placed copies -/
def hii_0Mots : Fin 2 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![0, 0, 4]⟩]

/-- the candidate normals -/
def hii_0Normals : List Q3 :=
  [![1, 0, -1], ![1, -1, 0], ![0, 1, 0], ![1, 1, 0], ![1, 2, -1], ![1, -2, -1], ![1, 0, 1]]

/-- the period basis -/
def hii_0Basis : Fin 3 → Q3 := ![![-1, 1, -1], ![-1, -1, -1], ![0, 0, 4]]

def hii_0Cert : Cert where
  corners := hii_0Corners
  m := 2
  mot := hii_0Mots
  basis := hii_0Basis
  reach := 1
  normals := hii_0Normals
  tets := [(0, 1, 5, 2), (0, 2, 6, 3), (0, 2, 5, 4), (0, 2, 4, 6)]

/-- **the certificate checks** -/
theorem hii_0Cert_check : hii_0Cert.check = true := by decide +kernel

/-- the motions commute with the family map -/
theorem hii_0Cert_comm : ∀ k, (hii_0Cert.mot k).diagOK = true := by decide +kernel

/-- every member of 6-II-0 is the image of the base member under `diag(p, q, s p)` -/
theorem hii_0Map_piece (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    iiMap p q s hp hq hs '' hii_0Cert.piece = goldberg6II0 p q s := by
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg6II0]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, hii_0Cert, hii_0Corners,
    cornerSet_cons, cornerSet_nil, insert_empty_eq, image_insert_eq, image_singleton, iiMap_toSp]
  repeat' first | apply insert_eq_of | apply singleton_eq_of | apply pt3_eq
  all_goals (push_cast; ring)

/-- **every member of Goldberg's 6-II-0 fills space** (`p, q, s > 0`) -/
theorem goldberg6II0_fillsSpace (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    FillsSpace (goldberg6II0 p q s) := by
  have h := Cert.tiles_conj hii_0Cert_check (iiMap p q s hp hq hs) (fun k z => by
    rw [iiMap, diagE_apply, diagE_apply]
    exact Mot.linR_diagL _ (hii_0Cert_comm k) _ z)
  rw [hii_0Map_piece] at h
  exact ⟨_, _, h⟩

end GoldbergRevisited
