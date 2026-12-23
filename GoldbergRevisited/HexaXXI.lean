module

public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.FamilyIII
public import GoldbergRevisited.Statement
public import GoldbergRevisited.HexaTriPrism  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-XXI (1980, frustum of a rhombic pyramid): every member fills space

The cube of edge 2 less a corner cube (seven unit cubes), compressed or expanded by the factor `lam` along its 3-fold
axis `x = y = z`, cut into three congruent parts by half-planes through the axis and edges (M. Goldberg, Some
overlooked convex polyhedral space-fillers, Geom. Dedicata 9 (1980) 375–379, Fig. 4). The seven-cube cluster tiles
space by the lattice spanned by `(1, 0, 3)`, `(0, 1, 5)`, `(0, 0, 7)` (the seven unit cubes are distinct modulo it;
ours, a certificate device only, instead of Goldberg's bow-tie layers).

**Base member** `lam = 1`, certificate `hxxiCert` (`scripts/hexa_certs.py`), checked by `decide +kernel`; the three
motions are the cyclic permutation matrices (`Mot.circOK`). **Family.** The stretch by `lam` along `x = y = z` is the
circulant map `iiiMap ((lam + 2) / 3) ((lam - 1) / 3)` (`z ↦ z + (lam - 1)/3 · (z₀ + z₁ + z₂) (1, 1, 1)`), invertible
for `lam ≠ 0`, commuting with the motions; `Cert.tiles_conj` carries the tiling to every member (stated for
`lam > 0`, Goldberg's range).
-/

namespace GoldbergRevisited

open Set

/-- the corners -/
def hxxiCorners : List Q3 := [![0, 0, 0], ![2, 0, 0], ![2, 2, 0], ![0, 2, 0], ![1, 1, 1], ![2, 1, 1], ![2, 2, 1], ![1, 2, 1]]

/-- the 3 placed copies -/
def hxxiMots : Fin 3 → Mot := ![
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![-1, 1, 2]⟩,
  ⟨![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]], ![0, 0, 0]⟩,
  ⟨![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]], ![-1, 2, 0]⟩]

/-- the candidate normals -/
def hxxiNormals : List Q3 :=
  [![0, 0, 1], ![0, 1, -1], ![1, -1, 0], ![1, 0, -1], ![0, 1, 0], ![1, 0, 0], ![0, 1, -2], ![2, 0, -1], ![1, -2, 0], ![1, 0, -2], ![1, -1, 1], ![2, -1, 0], ![1, 1, -1], ![0, 2, -1], ![1, -1, -1]]

/-- the period basis -/
def hxxiBasis : Fin 3 → Q3 := ![![-1, -1, -1], ![-1, 1, 2], ![0, 1, -2]]

def hxxiCert : Cert where
  corners := hxxiCorners
  m := 3
  mot := hxxiMots
  basis := hxxiBasis
  reach := 1
  normals := hxxiNormals
  tets := [(0, 1, 2, 6), (0, 1, 6, 5), (0, 2, 3, 7), (0, 2, 7, 6), (0, 4, 5, 6), (0, 4, 6, 7)]

/-- **the certificate checks** -/
theorem hxxiCert_check : hxxiCert.check = true := by decide +kernel

/-- the motions commute with the family map -/
theorem hxxiCert_comm : ∀ k, (hxxiCert.mot k).circOK = true := by decide +kernel

theorem xxi_h1 (lam : ℝ) : (lam + 2) / 3 ≠ (lam - 1) / 3 := by
  intro h; linarith

theorem xxi_h2 {lam : ℝ} (hl : 0 < lam) : (lam + 2) / 3 + 2 * ((lam - 1) / 3) ≠ 0 := by
  intro h; linarith

/-- every member of 6-XXI is the image of the base member `lam = 1` under the stretch along `x = y = z` -/
theorem hxxiMap_piece (lam : ℝ) (hl : 0 < lam) :
    iiiMap ((lam + 2) / 3) ((lam - 1) / 3) (xxi_h1 lam) (xxi_h2 hl) '' hxxiCert.piece = goldberg6XXI lam := by
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg6XXI]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, hxxiCert, hxxiCorners,
    cornerSet_cons, cornerSet_nil, insert_empty_eq, image_insert_eq, image_singleton, iiiMap_toSp]
  repeat' first | apply insert_eq_of | apply singleton_eq_of | apply pt3_eq
  all_goals (push_cast; ring)

/-- **every member of Goldberg's 6-XXI fills space** (`lam > 0`) -/
theorem goldberg6XXI_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg6XXI lam) := by
  have h := Cert.tiles_conj hxxiCert_check (iiiMap ((lam + 2) / 3) ((lam - 1) / 3) (xxi_h1 lam) (xxi_h2 hl))
    (fun k z => by
      rw [iiiMap, circE_apply, circE_apply]
      exact Mot.linR_circL _ (hxxiCert_comm k) _ _ z)
  rw [hxxiMap_piece lam hl] at h
  exact ⟨_, _, h⟩

end GoldbergRevisited
