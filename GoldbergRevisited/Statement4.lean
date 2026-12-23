module

public import GoldbergRevisited.Statement
public import GoldbergRevisited.P4Slice3  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg Revisited, Part IV: the definitions of the statements (copied from Challenge.lean)

The namespace `GoldbergRevisited.Octahedra` of `Challenge.lean`, copied word for word, in the same order. The Part I and
Part II definitions that precede it in `Challenge.lean` are those of `GoldbergRevisited/Statement.lean`, word for word and
first in that module. The definitions here contain no proofs and no pattern matches, so they create no auxiliary constants.
-/

namespace GoldbergRevisited

namespace Octahedra

open Set

/-- Goldberg's gabled rhombohedron (one member) -/
def gable : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 1], !₂[(1/6), (-1/3), (1/2)], !₂[(1/6), (2/3), (3/2)], !₂[1, 0, 1], !₂[1, 1, 0], !₂[1, 1, 2], !₂[1, 2, 1], !₂[(4/3), (11/6), (1/2)], !₂[2, 1, 1], !₂[2, 2, 2], !₂[(7/3), (11/6), (3/2)]}

/-- Goldberg's fused triangular prisms (one member) -/
def fused : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[0, (1/3), (-1/2)], !₂[0, 1, 0], !₂[1, 0, (3/4)], !₂[1, 1, (3/4)], !₂[2, 0, 0], !₂[2, (1/3), (-1/2)], !₂[2, 1, 0]}

/-- Goldberg's double bee-cell (the trapezo-rhombic dodecahedron, one member) -/
def doubleBee : Set Space := convexHull ℝ {!₂[(-1), 0, 0], !₂[(-1/2), (-1/2), (-1/2)], !₂[(-1/2), (-1/2), (1/2)], !₂[(-1/2), (1/2), (-1/2)], !₂[(-1/3), (2/3), (2/3)], !₂[(-1/6), (-1/6), (5/6)], !₂[(-1/6), (5/6), (-1/6)], !₂[0, (-1), 0], !₂[0, 0, (-1)], !₂[(1/2), (-1/2), (-1/2)], !₂[(1/2), (1/2), (1/2)], !₂[(2/3), (-1/3), (2/3)], !₂[(2/3), (2/3), (-1/3)], !₂[(5/6), (-1/6), (-1/6)]}

/-- Goldberg's rectangular honeycomb cell 12-II with unequal caps (one member) -/
def cell12a : Set Space := convexHull ℝ {!₂[(-1), (-3/2), (-13/8)], !₂[(-1), (-3/2), (41/30)], !₂[(-1), 0, (-2)], !₂[(-1), 0, (5/3)], !₂[(-1), (3/2), (-13/8)], !₂[(-1), (3/2), (41/30)], !₂[0, (-3/2), (-17/8)], !₂[0, (-3/2), (17/10)], !₂[0, 0, (-5/2)], !₂[0, 0, 2], !₂[0, (3/2), (-17/8)], !₂[0, (3/2), (17/10)], !₂[1, (-3/2), (-13/8)], !₂[1, (-3/2), (41/30)], !₂[1, 0, (-2)], !₂[1, 0, (5/3)], !₂[1, (3/2), (-13/8)], !₂[1, (3/2), (41/30)]}

/-- Goldberg's trapezoidal honeycomb cell 12-V (one member) -/
def trap12V : Set Space := convexHull ℝ {!₂[(-3/2), 1, (-2)], !₂[(-3/2), 1, 2], !₂[(-1), 0, (-29/12)], !₂[(-1), 0, (29/12)], !₂[(-1/2), (-1), (-2)], !₂[(-1/2), (-1), 2], !₂[0, (-1), (-25/12)], !₂[0, (-1), (25/12)], !₂[0, (1/2), (-17/6)], !₂[0, (1/2), (17/6)], !₂[0, 1, (-11/4)], !₂[0, 1, (11/4)], !₂[(1/2), (-1), (-2)], !₂[(1/2), (-1), 2], !₂[1, 0, (-29/12)], !₂[1, 0, (29/12)], !₂[(3/2), 1, (-2)], !₂[(3/2), 1, 2]}

/-- the join of 8-XXI (one member) -/
def join21 : Set Space := convexHull ℝ {!₂[0, 0, (-1/2)], !₂[0, 0, 1], !₂[(1/4), (3/4), 0], !₂[(3/4), (-1/4), 0], !₂[(3/4), (1/4), (-1)], !₂[(3/4), (1/4), 2], !₂[1, 0, (-1/2)], !₂[1, 0, 1]}

/-- the join of 8-XXI-1 (one member) -/
def join21i : Set Space := convexHull ℝ {!₂[0, 0, (-1/2)], !₂[0, 0, (4/3)], !₂[(1/4), (3/4), 0], !₂[(1/4), (3/4), (1/3)], !₂[(3/4), (-1/4), 0], !₂[(3/4), (-1/4), (1/3)], !₂[(3/4), (1/4), (-1)], !₂[(3/4), (1/4), (7/3)], !₂[1, 0, (-1/2)], !₂[1, 0, (4/3)]}

/-- Goldberg's ten-of-diamonds -/
def tenOfDiamonds : Set Space := convexHull ℝ {!₂[1, 0, 0], !₂[(-1), 0, 0], !₂[0, (1/2), 0], !₂[0, (-1/2), 0], !₂[0, 1, 1], !₂[0, (-1), 1], !₂[(1/2), 0, 1], !₂[(-1/2), 0, 1]}

def todLow : Set Space := tenOfDiamonds ∩ {z | inner ℝ (!₂[0, 0, 1] : Space) z ≤ 1 / 2}

/-- the pencil cube -/
def pencil : Set Space := convexHull ℝ {!₂[-1, -1, -1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[-1, 1, 1], !₂[1, -1, -1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[1, 1, 1], !₂[0, 0, -2], !₂[0, 0, 2]}

def pencilHalf : Set Space := pencil ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- the truncated octahedron -/
def truncOct : Set Space := convexHull ℝ {!₂[2, 1, 0], !₂[2, 0, 1], !₂[2, 0, -1], !₂[2, -1, 0], !₂[-2, 1, 0], !₂[-2, 0, 1], !₂[-2, 0, -1], !₂[-2, -1, 0], !₂[1, 2, 0], !₂[0, 2, 1], !₂[0, 2, -1], !₂[-1, 2, 0], !₂[1, -2, 0], !₂[0, -2, 1], !₂[0, -2, -1], !₂[-1, -2, 0], !₂[1, 0, 2], !₂[0, 1, 2], !₂[0, -1, 2], !₂[-1, 0, 2], !₂[1, 0, -2], !₂[0, 1, -2], !₂[0, -1, -2], !₂[-1, 0, -2]}

def p4XVIIIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[1, 2, -1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-1, 1, -2] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-2, -1, -1] : Space) z}

def p4XIXcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[0, 1, -1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-1, 0, -1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-1, -1, 0] : Space) z}

def p4XXVIIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[-3, -1, -2] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-2, -3, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, -2, 3] : Space) z}

def p4XXXIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[1, 1, -2] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[2, -1, -1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, 1, 1] : Space) z}

/-- Goldberg's sixteen-faced 16-I -/
def cell16 : Set Space := convexHull ℝ {!₂[(-3), (-1), 1], !₂[(-3), 1, (-1)], !₂[(-2), (-2), 2], !₂[(-2), 2, (-2)], !₂[(-1), (-3), 1], !₂[(-1), (-1), 3], !₂[(-1), 1, (-3)], !₂[(-1), 3, (-1)], !₂[1, (-3), (-1)], !₂[1, (-1), (-3)], !₂[1, 1, 3], !₂[1, 3, 1], !₂[2, (-2), (-2)], !₂[2, 2, 2], !₂[3, (-1), (-1)], !₂[3, 1, 1]}

def cell16Half : Set Space := cell16 ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

def q16cone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[0, 1, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, 0, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, 1, 0] : Space) z}

def cell16Quarter : Set Space := cell16 ∩ q16cone

def wXXXIIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[(-5), 3, 2] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[(-3), (-2), 5] : Space) z}

def wXXXVIcone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[(-1), 0, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[0, (-1), 1] : Space) z}

def capPrism1 : Set Space := convexHull ℝ {!₂[-1, -1, 0], !₂[-1, -1, 1], !₂[-1, 1, 0], !₂[-1, 1, 1], !₂[1, -1, 0], !₂[1, -1, 1], !₂[1, 1, 0], !₂[0, 0, 2], !₂[1, 1, 1]}

def capPrism2 : Set Space := convexHull ℝ {!₂[-1, -1, 0], !₂[-1, -1, 2], !₂[-1, 1, 0], !₂[-1, 1, 2], !₂[1, -1, 0], !₂[1, -1, 2], !₂[1, 1, 0], !₂[0, 0, 3], !₂[1, 1, 2]}

def capPrism4 : Set Space := convexHull ℝ {!₂[-1, -1, 0], !₂[-1, -1, 4], !₂[-1, 1, 0], !₂[-1, 1, 4], !₂[1, -1, 0], !₂[1, -1, 4], !₂[1, 1, 0], !₂[0, 0, 5], !₂[1, 1, 4]}

def bipyramid : Set Space :=
  convexHull ℝ {!₂[1, 1, 0], !₂[1, -1, 0], !₂[-1, -1, 0], !₂[-1, 1, 0], !₂[0, 0, 1], !₂[0, 0, -1]}

/-- the cell 12-II (and the rhombic dodecahedron, the square honeycomb cell): half-widths `a`, `b`, caps `u`, `w`, half-height `L` -/
def cell12 (a b u w L : ℝ) : Set Space :=
  convexHull ℝ {!₂[a, b, L], !₂[a, -b, L], !₂[-a, b, L], !₂[-a, -b, L], !₂[a, b, -L], !₂[a, -b, -L], !₂[-a, b, -L], !₂[-a, -b, -L], !₂[a, 0, L + w], !₂[-a, 0, L + w], !₂[0, b, L + u], !₂[0, -b, L + u], !₂[0, 0, L + u + w], !₂[a, 0, -(L + w)], !₂[-a, 0, -(L + w)], !₂[0, b, -(L + u)], !₂[0, -b, -(L + u)], !₂[0, 0, -(L + u + w)]}

/-- the prism over the centrally symmetric hexagon with a mirror line (Part III) -/
def hexQ (w b c L dx : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, b + c, 0], !₂[w, b, 0], !₂[w, -b, 0], !₂[0, -(b + c), 0], !₂[-w, -b, 0], !₂[-w, b, 0], !₂[dx, b + c, L], !₂[w + dx, b, L], !₂[w + dx, -b, L], !₂[dx, -(b + c), L], !₂[-w + dx, -b, L], !₂[-w + dx, b, L]}

/-- Part III's pinwheel pieces of height `H` (7-XXVII, 7-XXVIII, 7-XXIX), without the prism below (`g = 0`) -/
def pinH (f H : ℝ) : Set Space := convexHull ℝ {!₂[1 - 2 * f, 1, -H], !₂[1, 2 * f - 1, -H], !₂[0, 0, 0], !₂[1, 1, 0], !₂[1, 1 - 2 * f, H], !₂[1, 1, -H - 0], !₂[1 - 2 * f, 1, -H - 0], !₂[1, 2 * f - 1, -H - 0], !₂[0, 0, -H - 0]}

def pin6H (f H : ℝ) : Set Space := convexHull ℝ {!₂[1 - f / 2, Real.sqrt 3 * f / 2, -H], !₂[1 / 2 + f / 2, -(Real.sqrt 3 / 2) + Real.sqrt 3 * f / 2, -H], !₂[0, 0, 0], !₂[1, 0, 0], !₂[1 - f / 2, -(Real.sqrt 3 * f / 2), H], !₂[1, 0, -H - 0], !₂[1 - f / 2, Real.sqrt 3 * f / 2, -H - 0], !₂[1 / 2 + f / 2, -(Real.sqrt 3 / 2) + Real.sqrt 3 * f / 2, -H - 0], !₂[0, 0, -H - 0]}

def pin3H (f H : ℝ) : Set Space := convexHull ℝ {!₂[1 - 3 * f / 2, Real.sqrt 3 * f / 2, -H], !₂[3 * f / 2 - 1 / 2, Real.sqrt 3 * f / 2 - Real.sqrt 3 / 2, -H], !₂[0, 0, 0], !₂[1, 0, 0], !₂[1 - 3 * f / 2, -(Real.sqrt 3 * f / 2), H], !₂[1, 0, -H - 0], !₂[1 - 3 * f / 2, Real.sqrt 3 * f / 2, -H - 0], !₂[3 * f / 2 - 1 / 2, Real.sqrt 3 * f / 2 - Real.sqrt 3 / 2, -H - 0], !₂[0, 0, -H - 0]}

def zslab (h : ℝ) : Set Space := {z | -h ≤ z 2 ∧ z 2 ≤ h}

/-- the regular hexagonal prism of inradius `1/2` and height `2h` (corners on the x- and y-axes as in 8-XXVII-0) -/
def hexT (h : ℝ) : Set Space :=
  (fun z : Space => !₂[-(Real.sqrt 3 / 3) * z 1, Real.sqrt 3 / 3 * z 0, z 2]) ''
    ({z | 0 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3 / 2} ∩ {z | 0 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3 / 2} ∩
      {z | Real.sqrt 3 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩ {z | -Real.sqrt 3 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩
      {z | -Real.sqrt 3 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩ {z | Real.sqrt 3 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩
      {z | 0 * z 0 + 0 * z 1 + 1 * z 2 ≤ h} ∩ {z | 0 * z 0 + 0 * z 1 + -1 * z 2 ≤ h})

/-- Part III's prism over the type-2 pentagon `(0, 3/8), (-1/4, 5/8), (-11/8, 1/2), (-1, -3/8), (-3/8, -1/2)` of height `H` -/
def pent7II (H : ℝ) : Set Space :=
  convexHull ℝ ((fun p : ℝ × ℝ => !₂[p.1, p.2, 0]) '' {(0, 3 / 8), (-1 / 4, 5 / 8), (-1 / 4 - 1 / 2 * (2 + -1 / 4), 5 / 8 + 1 / 2 * (3 / 8 - 5 / 8)), (-1, -(3 / 8)), (-1 / 4 - 1 / 2 * (2 + -1 / 4) + 1, -(5 / 8 + 1 / 2 * (3 / 8 - 5 / 8)))} ∪
    (fun p : ℝ × ℝ => !₂[p.1, p.2, H]) '' {(0, 3 / 8), (-1 / 4, 5 / 8), (-1 / 4 - 1 / 2 * (2 + -1 / 4), 5 / 8 + 1 / 2 * (3 / 8 - 5 / 8)), (-1, -(3 / 8)), (-1 / 4 - 1 / 2 * (2 + -1 / 4) + 1, -(5 / 8 + 1 / 2 * (3 / 8 - 5 / 8)))})

/-- the stretch by `lam` along `x = y = z` -/
noncomputable def stretch111 (lam : ℝ) : Space → Space :=
  fun z => !₂[(2 + lam) / 3 * z 0 + (lam - 1) / 3 * (z 1 + z 2), (2 + lam) / 3 * z 1 + (lam - 1) / 3 * (z 0 + z 2),
    (2 + lam) / 3 * z 2 + (lam - 1) / 3 * (z 0 + z 1)]

/-- the triangular frame `(u, v, z) ↦ (u + v/2, √3/2 · v, z)` -/
noncomputable def hexMap : Space → Space := fun z => !₂[z 0 + z 1 / 2, Real.sqrt 3 / 2 * z 1, z 2]

/-- Goldberg's thirteen-faced 13-III in the triangular frame (one member) -/
def cell13 : Set Space := convexHull ℝ {!₂[(-1), 1, (1/2)], !₂[(-1), 1, (3/2)], !₂[(-2/3), (1/3), 0], !₂[(-2/3), (1/3), 2], !₂[(-1/3), (-1/3), 0], !₂[(-1/3), (-1/3), 2], !₂[(-1/3), (2/3), 0], !₂[(-1/3), (2/3), 2], !₂[0, (-1), (1/2)], !₂[0, (-1), (3/2)], !₂[0, 0, (5/2)], !₂[(1/3), (-2/3), 0], !₂[(1/3), (-2/3), 2], !₂[(1/3), (1/3), 0], !₂[(1/3), (1/3), 2], !₂[(2/3), (-1/3), 0], !₂[(2/3), (-1/3), 2], !₂[1, 0, (1/2)], !₂[1, 0, (3/2)]}

def t13cone : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[(-2), (-1), 0] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[(-1), 1, 0] : Space) z}

def p8IPrism : Set Space := convexHull ℝ {!₂[(-1), 1, (-1)], !₂[(-1), 1, 1], !₂[0, 0, (-1)], !₂[0, 0, 1], !₂[1, 3, (-1)], !₂[1, 3, 1], !₂[2, 0, (-1)], !₂[2, 0, 1], !₂[3, 3, (-1)], !₂[3, 3, 1], !₂[4, 1, (-1)], !₂[4, 1, 1]}

def p8IIPrism : Set Space := convexHull ℝ {!₂[0, 0, (-1)], !₂[0, 0, 1], !₂[1, 0, (-1)], !₂[1, 0, 1], !₂[1, 3, (-1)], !₂[1, 3, 1], !₂[2, 1, (-1)], !₂[2, 1, 1], !₂[3, 3, (-1)], !₂[3, 3, 1], !₂[3, 4, (-1)], !₂[3, 4, 1]}

def p8IIsPrism : Set Space := convexHull ℝ {!₂[(-39/50), (24/25), (-1)], !₂[(-39/50), (24/25), 1], !₂[(-1/2), 0, (-1)], !₂[(-1/2), 0, 1], !₂[(-9/50), (44/25), (-1)], !₂[(-9/50), (44/25), 1], !₂[(9/50), (44/25), (-1)], !₂[(9/50), (44/25), 1], !₂[(1/2), 0, (-1)], !₂[(1/2), 0, 1], !₂[(39/50), (24/25), (-1)], !₂[(39/50), (24/25), 1]}

def p8IIIPrism : Set Space := convexHull ℝ {!₂[(-1), (3/2), (-1)], !₂[(-1), (3/2), 1], !₂[0, 0, (-1)], !₂[0, 0, 1], !₂[0, 2, (-1)], !₂[0, 2, 1], !₂[(3/2), (-1/2), (-1)], !₂[(3/2), (-1/2), 1], !₂[(3/2), 1, (-1)], !₂[(3/2), 1, 1], !₂[2, 0, (-1)], !₂[2, 0, 1]}

def p8I1Prism : Set Space := convexHull ℝ {!₂[(-1), 0, (-1)], !₂[(-1), 0, (3/2)], !₂[(-1), 1, (-1/2)], !₂[(-1), 1, (5/2)], !₂[0, (-1), (-1/2)], !₂[0, (-1), 1], !₂[0, 1, (1/2)], !₂[0, 1, 3], !₂[1, (-1), (1/2)], !₂[1, (-1), (3/2)], !₂[1, 0, 1], !₂[1, 0, (5/2)]}

def p8I2Prism : Set Space := convexHull ℝ {!₂[(-1), 0, (-1)], !₂[(-1), 0, (9/2)], !₂[(-1), 1, (-1/2)], !₂[(-1), 1, 5], !₂[0, (-1), (-1/2)], !₂[0, (-1), (7/2)], !₂[0, 1, (1/2)], !₂[0, 1, (9/2)], !₂[1, (-1), (1/2)], !₂[1, (-1), 3], !₂[1, 0, 1], !₂[1, 0, (7/2)]}

def p8XXIIPrism : Set Space := convexHull ℝ {!₂[0, 0, (-1/2)], !₂[0, 0, 1], !₂[(1/4), (3/4), 0], !₂[(3/4), (1/4), (-1)], !₂[(3/4), (1/4), 2], !₂[1, (-1/4), 0], !₂[1, 0, (-1/2)], !₂[1, 0, 1]}

def p8XXIIIPrism : Set Space := convexHull ℝ {!₂[(-1/2), (3/4), 0], !₂[0, 0, (-1/2)], !₂[0, 0, 1], !₂[(1/2), (1/4), (-1)], !₂[(1/2), (1/4), 2], !₂[(3/4), (-1/4), 0], !₂[1, 0, (-1/2)], !₂[1, 0, 1]}

def p8XXIIiPrism : Set Space := convexHull ℝ {!₂[0, 0, (-1/2)], !₂[0, 0, (4/3)], !₂[(1/4), (3/4), 0], !₂[(1/4), (3/4), (1/3)], !₂[(3/4), (1/4), (-1)], !₂[(3/4), (1/4), (7/3)], !₂[1, (-1/4), 0], !₂[1, (-1/4), (1/3)], !₂[1, 0, (-1/2)], !₂[1, 0, (4/3)]}

def p8XXIIIiPrism : Set Space := convexHull ℝ {!₂[(-1/2), (3/4), 0], !₂[(-1/2), (3/4), (1/3)], !₂[0, 0, (-1/2)], !₂[0, 0, (4/3)], !₂[(1/2), (1/4), (-1)], !₂[(1/2), (1/4), (7/3)], !₂[(3/4), (-1/4), 0], !₂[(3/4), (-1/4), (1/3)], !₂[1, 0, (-1/2)], !₂[1, 0, (4/3)]}

/-- **face data**: `P` is the convex hull of `nv` distinct corners `V i`; the `nf` planes `⟪(N j).1, z⟫ = (N j).2` have every corner
on the side `≤`; `I i j` says exactly which corners lie on which plane; each plane carries three corners that are not on a line (a
face), each corner lies on at least three planes (a vertex), and distinct planes carry distinct corner sets. An edge is a pair of
planes sharing two corners: there are `ne`, and `nv - ne + nf = 2`. `fs` lists `(k, number of faces with k corners)` and `vs`
lists `(k, number of corners on k faces)`, each complete; read from the largest `k` down, these are Goldberg's face-vertex formula. -/
def FaceData (P : Set Space) (nv nf ne : ℕ) (fs vs : List (ℕ × ℕ)) : Prop :=
  ∃ (V : Fin nv → Space) (N : Fin nf → Space × ℝ) (I : Fin nv → Fin nf → Bool),
    P = convexHull ℝ (Set.range V) ∧ Function.Injective V ∧
    (∀ i j, inner ℝ (N j).1 (V i) ≤ (N j).2) ∧
    (∀ i j, inner ℝ (N j).1 (V i) = (N j).2 ↔ I i j = true) ∧
    (∀ j, (N j).1 ≠ 0) ∧
    (∀ j, ∃ a b c, I a j = true ∧ I b j = true ∧ I c j = true ∧ LinearIndependent ℝ ![V b - V a, V c - V a]) ∧
    (∀ i, 3 ≤ (Finset.univ.filter fun j => I i j = true).card) ∧
    (∀ j k, j ≠ k → ∃ i, I i j ≠ I i k) ∧
    (Finset.univ.filter fun p : Fin nf × Fin nf =>
      p.1 < p.2 ∧ 2 ≤ (Finset.univ.filter fun i => I i p.1 = true ∧ I i p.2 = true).card).card = ne ∧
    nv + nf = ne + 2 ∧
    (∀ q ∈ fs, (Finset.univ.filter fun j => (Finset.univ.filter fun i => I i j = true).card = q.1).card = q.2) ∧
    (∀ q ∈ vs, (Finset.univ.filter fun i => (Finset.univ.filter fun j => I i j = true).card = q.1).card = q.2) ∧
    (fs.map Prod.snd).sum = nf ∧ (vs.map Prod.snd).sum = nv

/-- `diag(a, a, c)` -/
def diagMap (a c : ℝ) : Space → Space := fun z => !₂[a * z 0, a * z 1, c * z 2]

/-- `x ↦ a x` times the map `[[p, q], [r, s]]` of the `(y, z)`-plane -/
def yzMap (a p q r s : ℝ) : Space → Space := fun z => !₂[a * z 0, p * z 1 + q * z 2, r * z 1 + s * z 2]

/-- `s I + k u uᵀ`, `u = (1, 1, -1)` -/
def axisMap (s k : ℝ) : Space → Space := fun z =>
  !₂[(s + k) * z 0 + k * z 1 - k * z 2, k * z 0 + (s + k) * z 1 - k * z 2, -k * z 0 - k * z 1 + (s + k) * z 2]

/-- the mirror `x ↔ y` -/
def swapXY : Space → Space := fun z => !₂[z 1, z 0, z 2]

/-- **8-I (one member): the right prism over a hexagon of the first family, not centrally symmetric** -/
def goldberg8I : Set Space :=
  p8IPrism

/-- **8-II (one member): the right prism over a hexagon of the second family only** -/
def goldberg8II : Set Space :=
  p8IIPrism

/-- **8-III (one member): the right prism over a symmetric hexagon of the third family** -/
def goldberg8III : Set Space :=
  hexMap '' p8IIIPrism

/-- **8-I-1 (one member): the segment of the column over the regular hexagon between planes P_0 and P_1 of Goldberg's Fig. 1** -/
def goldberg8I1 : Set Space :=
  hexMap '' p8I1Prism

/-- **8-I-2 (one member): the segment between P_0 and P_2** -/
def goldberg8I2 : Set Space :=
  hexMap '' p8I2Prism

/-- **8-I-1 for every rise 2c and tilt ct: the column over the regular hexagon of unit circumradius between z = c t u_0 . (x, y) and z = 2 c + c t u_1 . (x, y), u_k turning by 60 degrees** -/
def goldberg8I1fam (c t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, c * t], !₂[(1/2), √3 / 2, c * ((1/2) * t)], !₂[(-1/2), √3 / 2, c * ((-1/2) * t)], !₂[(-1), 0, c * ((-1) * t)], !₂[(-1/2), -(√3 / 2), c * ((-1/2) * t)], !₂[(1/2), -(√3 / 2), c * ((1/2) * t)], !₂[1, 0, c * (2 + (1/2) * t)], !₂[(1/2), √3 / 2, c * (2 + t)], !₂[(-1/2), √3 / 2, c * (2 + (1/2) * t)], !₂[(-1), 0, c * (2 + (-1/2) * t)], !₂[(-1/2), -(√3 / 2), c * (2 + (-1) * t)], !₂[(1/2), -(√3 / 2), c * (2 + (-1/2) * t)]}

/-- **8-I-2 for every rise 4c and tilt ct: the segment between z = c t u_0 . (x, y) and z = 4 c + c t u_2 . (x, y)** -/
def goldberg8I2fam (c t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, c * t], !₂[(1/2), √3 / 2, c * ((1/2) * t)], !₂[(-1/2), √3 / 2, c * ((-1/2) * t)], !₂[(-1), 0, c * ((-1) * t)], !₂[(-1/2), -(√3 / 2), c * ((-1/2) * t)], !₂[(1/2), -(√3 / 2), c * ((1/2) * t)], !₂[1, 0, c * (4 + (-1/2) * t)], !₂[(1/2), √3 / 2, c * (4 + (1/2) * t)], !₂[(-1/2), √3 / 2, c * (4 + t)], !₂[(-1), 0, c * (4 + (1/2) * t)], !₂[(-1/2), -(√3 / 2), c * (4 + (-1/2) * t)], !₂[(1/2), -(√3 / 2), c * (4 + (-1) * t)]}

/-- **8-XXII (one member): the join of two 7-XXVIII pieces of different heights** -/
def goldberg8XXII : Set Space :=
  hexMap '' p8XXIIPrism

/-- **8-XXIII (one member): the join of two 7-XXIX pieces of different heights** -/
def goldberg8XXIII : Set Space :=
  hexMap '' p8XXIIIPrism

/-- **8-XXII-1 (one member): 8-XXII with a prism over the quadrilateral inserted** -/
def goldberg8XXII1 : Set Space :=
  hexMap '' p8XXIIiPrism

/-- **8-XXIII-1 (one member): 8-XXIII with a prism over the quadrilateral inserted** -/
def goldberg8XXIII1 : Set Space :=
  hexMap '' p8XXIIIiPrism

/-- **8-II-s and 8-II-s-0: halves of a symmetric member of 8-II by planes through its 2-fold axis** -/
def goldberg8IIs (t r : ℝ) : Set Space :=
  p8IIsPrism ∩ {z | inner ℝ (!₂[(-44/25) * t, 0 * t, r] : Space) z ≤ 0 * t}

/-- **8-III-s and 8-III-s-0: halves of 8-III by planes through its 2-fold axis** -/
def goldberg8IIIs (t r : ℝ) : Set Space :=
  hexMap '' (p8IIIPrism ∩ {z | inner ℝ (!₂[(3/2) * t, 3 * t, r] : Space) z ≤ 3 * t})

/-- **8-IV: central halves of the prism over a centrally symmetric hexagon with a mirror line** -/
def goldberg8IV (w b c L dx n₀ n₁ n₂ d : ℝ) : Set Space :=
  hexQ w b c L dx ∩ {z | inner ℝ (!₂[n₀, n₁, n₂] : Space) z ≤ d}

/-- **8-V: the square bipyramid stretched along its 3-fold axis** -/
def goldberg8V (lam : ℝ) : Set Space :=
  stretch111 lam '' bipyramid

/-- **8-XXIX: central halves of 8-V** -/
def goldberg8XXIX (lam : ℝ) (n : Space) : Set Space :=
  goldberg8V lam ∩ {z | inner ℝ n z ≤ 0}

/-- **8-VI: the gabled rhombohedron** -/
def goldberg8VI : Set Space :=
  gable

/-- **8-VI-0: the fused prisms** -/
def goldberg8VI0 : Set Space :=
  fused

/-- **8-VII-1: halves of the capped cube through its axis** -/
def goldberg8VII1 (a b : ℝ) : Set Space :=
  capPrism2 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VII-2: halves of the capped double cube** -/
def goldberg8VII2 (a b : ℝ) : Set Space :=
  capPrism4 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VII-3: halves of the capped half-cube** -/
def goldberg8VII3 (a b : ℝ) : Set Space :=
  capPrism1 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VIII: half of the double bee-cell by its mirror** -/
def goldberg8VIII : Set Space :=
  doubleBee ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-IX: half of 12-II through four edges** -/
def goldberg8IX (a b u w L : ℝ) : Set Space :=
  cell12 a b u w L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-IX from 12-II with unequal caps** -/
def goldberg8IXa : Set Space :=
  cell12a ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-X: a quarter of the ten-of-diamonds** -/
def goldberg8X : Set Space :=
  todLow ∩ {z | inner ℝ (!₂[1, 1 / 2, 0] : Space) z ≤ 0}

/-- **8-XI: a quarter of the ten-of-diamonds** -/
def goldberg8XI : Set Space :=
  todLow ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XII: a quarter of the pencil cube** -/
def goldberg8XII : Set Space :=
  pencilHalf ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XIII: a quarter of the rhombic dodecahedron** -/
def goldberg8XIII : Set Space :=
  cell12 (Real.sqrt 2) (Real.sqrt 2) 1 1 0 ∩ {z | inner ℝ (!₂[0, 0, -1] : Space) z ≤ 0} ∩ {z | inner ℝ (!₂[2, -1, 0] : Space) z ≤ 0}

/-- **13-III (one member)** -/
def goldberg13III : Set Space :=
  hexMap '' cell13

/-- **8-XIV: a third of 13-III** -/
def goldberg8XIV : Set Space :=
  hexMap '' (cell13 ∩ t13cone)

/-- **8-XV: a quarter of the square honeycomb cell** -/
def goldberg8XV : Set Space :=
  (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[-1, -1, 2] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XVI** -/
def goldberg8XVI : Set Space :=
  (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XVII** -/
def goldberg8XVII : Set Space :=
  (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[3, 0, -4] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XVIII: a sixth of the truncated octahedron** -/
def goldberg8XVIII : Set Space :=
  truncOct ∩ p4XVIIIcone

/-- **8-XIX** -/
def goldberg8XIX : Set Space :=
  truncOct ∩ p4XIXcone

/-- **8-XX: half of 12-V by its mirror** -/
def goldberg8XX : Set Space :=
  trap12V ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-XXI (one member)** -/
def goldberg8XXI : Set Space :=
  join21

/-- **8-XXI-1 (one member)** -/
def goldberg8XXI1 : Set Space :=
  join21i

/-- **8-XXIV: slices of 7-XXVII** -/
def goldberg8XXIV (f H h : ℝ) : Set Space :=
  pinH f H ∩ zslab h

/-- **8-XXV: slices of 7-XXVIII** -/
def goldberg8XXV (f H h : ℝ) : Set Space :=
  pin6H f H ∩ zslab h

/-- **8-XXVI: slices of 7-XXIX** -/
def goldberg8XXVI (f H h : ℝ) : Set Space :=
  pin3H f H ∩ zslab h

/-- **8-XXVII** -/
def goldberg8XXVII : Set Space :=
  truncOct ∩ p4XXVIIcone

/-- **8-XXVII-0: hexagonal cuts of 7-XXIX** -/
def goldberg8XXVII0 (f H h : ℝ) : Set Space :=
  pin3H f H ∩ hexT h

/-- **8-XXVIII: halves of the symmetric pentagonal prism through its 2-fold axis** -/
def goldberg8XXVIII (H k : ℝ) : Set Space :=
  pent7II H ∩ {z | inner ℝ (!₂[k, -k, 1] : Space) z ≤ H / 2 - 5 / 8 * k}

/-- **8-XXXI** -/
def goldberg8XXXI : Set Space :=
  truncOct ∩ p4XXXIcone

/-- **8-XXXII: a third of the nine-faced quarter of 16-I** -/
def goldberg8XXXII : Set Space :=
  cell16Quarter ∩ wXXXIIcone

/-- **8-XXXIII: a quarter of 16-I** -/
def goldberg8XXXIII : Set Space :=
  cell16Half ∩ {z | inner ℝ (!₂[0, 1, -1] : Space) z ≤ 0}

/-- **8-XXXIV: a quarter of 16-I** -/
def goldberg8XXXIV : Set Space :=
  cell16Half ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XXXV: half of the pencil cube** -/
def goldberg8XXXV : Set Space :=
  pencil ∩ {z | inner ℝ (!₂[0, 1, -1] : Space) z ≤ 0}

/-- **7-XXXVI: a third of the nine-faced quarter of 16-I** -/
def goldberg7XXXVI : Set Space :=
  cell16Quarter ∩ wXXXVIcone

end Octahedra

end GoldbergRevisited
