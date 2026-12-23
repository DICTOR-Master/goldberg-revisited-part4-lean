module

public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.Statement
public import GoldbergRevisited.Hepta7Vp53  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-XX (1/2 of the diamond-seven) fills space; our 6-XX-0 (every stretch of it) fills space

**6-XX.** The diamond-seven (M. Goldberg, Several new space-filling polyhedra, Geom. Dedicata 5 (1976) §5; On the
space-filling hexahedra, Geom. Dedicata 6 (1977) §10): a Sommerville No. 1 tetrahedron with a No. 4 on each face at
one long edge, halved by the plane through the long diagonal of its rhombus face; the half has corners `(-1, 0, 0)`,
`(1, 0, 0)`, `(0, 0, 1)`, `(0, 1, 1)`, `(0, 1/2, 0)` (a No. 2 and a No. 4). The tiling: the Sommerville No. 1 honeycomb,
eight copies per period of the body-centred cubic lattice spanned by `(2, 0, 0)`, `(0, 2, 0)`, `(1, 1, 1)`.
Certificate `hxxCert` (`scripts/hexa_certs.py`), checked by `decide +kernel`.

**6-XX-0, our reconstruction.** The 1977 text gives no construction for 6-XX-0 (table p. 103: "double triangular
pyramid, 9 edges, 1/4 of square prism"). We take 6-XX stretched by `lam` along `y`, its right-angle edge. Every
motion of the certificate maps the `y`-axis to itself and the `xz`-plane to itself (`Mot.yBlockOK`), so each commutes
with `diag(1, lam, 1)`, and `Cert.tiles_conj` carries the tiling to every `lam ≠ 0` (stated for `lam > 0`). Goldberg's
"1/4 of square prism" is not reproduced.
-/

namespace GoldbergRevisited

open Set

/-- the corners -/
def hxxCorners : List Q3 := [![-1, 0, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1 / 2, 0]]

/-- the 8 placed copies -/
def hxxMots : Fin 8 → Mot := ![
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![2, 2, 0]⟩,
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩,
  ⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![1, 1, 1]⟩,
  ⟨![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![1, 1, 1]⟩,
  ⟨![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]], ![0, 1, 0]⟩,
  ⟨![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], ![2, 1, 0]⟩,
  ⟨![![0, 0, 1], ![0, -1, 0], ![-1, 0, 0]], ![0, 1, 0]⟩,
  ⟨![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]], ![0, 1, 0]⟩]

/-- the candidate normals -/
def hxxNormals : List Q3 :=
  [![0, 1, 0], ![0, 0, 1], ![1, 0, -1], ![1, 0, 1], ![1, 2, 1], ![1, -2, -1], ![1, -2, 1], ![1, 2, -1], ![1, 0, 0], ![0, 1, 1], ![0, 1, -1], ![1, -1, 0], ![1, 1, 0]]

/-- the period basis -/
def hxxBasis : Fin 3 → Q3 := ![![-1, -1, 1], ![-2, 0, 0], ![-1, -1, -1]]

def hxxCert : Cert where
  corners := hxxCorners
  m := 8
  mot := hxxMots
  basis := hxxBasis
  reach := 1
  normals := hxxNormals
  tets := [(0, 1, 3, 2), (0, 1, 4, 3)]

/-- **the certificate checks** -/
theorem hxxCert_check : hxxCert.check = true := by decide +kernel

/-- the eight motions map the `y`-axis and the `xz`-plane to themselves -/
theorem hxxCert_yBlock : ∀ k, (hxxCert.mot k).yBlockOK = true := by decide +kernel

/-! ## 6-XX -/

theorem hxxCert_piece : hxxCert.piece = goldberg6XX := by
  rw [Cert.piece, hullL, goldberg6XX]
  congr 1
  simp only [hxxCert, hxxCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **6-XX fills space** -/
theorem goldberg6XX_fillsSpace : FillsSpace goldberg6XX :=
  hxxCert_piece ▸ Cert.fillsSpace hxxCert_check

/-! ## 6-XX-0 (our reconstruction): the stretch along `y` -/

/-- the stretch `diag(1, lam, 1)` -/
noncomputable def xxMap (lam : ℝ) (hl : 0 < lam) : Space ≃L[ℝ] Space :=
  diagE ![1, lam, 1] (by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact hl.ne'
    · exact one_ne_zero)

theorem xxMap_toSp (lam : ℝ) (hl : 0 < lam) (a b d : ℚ) :
    xxMap lam hl (toSp ![a, b, d]) = !₂[(a : ℝ), lam * b, d] := by
  rw [xxMap, diagE_apply]
  ext i
  fin_cases i <;> simp [diagL_apply, toSp]

theorem xxMap_piece (lam : ℝ) (hl : 0 < lam) : xxMap lam hl '' hxxCert.piece = goldberg6XX0 lam := by
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, goldberg6XX0]
  congr 1
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, hxxCert, hxxCorners,
    cornerSet_cons, cornerSet_nil, insert_empty_eq, image_insert_eq, image_singleton, xxMap_toSp]
  repeat' first | apply insert_eq_of | apply singleton_eq_of | apply pt3_eq
  all_goals (push_cast; ring)

/-- **every member of our 6-XX-0 fills space** (`lam > 0`; the reconstruction is ours, not Goldberg's) -/
theorem goldberg6XX0_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg6XX0 lam) := by
  have h := Cert.tiles_conj hxxCert_check (xxMap lam hl) (fun k z => by
    rw [xxMap, diagE_apply, diagE_apply]
    exact Mot.linR_diagL_yBlock _ (hxxCert_yBlock k) 1 lam z)
  rw [xxMap_piece] at h
  exact ⟨_, _, h⟩

end GoldbergRevisited
