module

public import GoldbergRevisited.Statement

@[expose] public section

/-!
# Goldberg Revisited, Part III: the heptahedra (statement definitions)

Verbatim copies, in the namespace `GoldbergRevisited.Heptahedra`, of the library definitions that the statements of the
Part III theorems use: Goldberg's heptahedra, each the convex hull of its corners or the part of a parent solid cut off by
planes, with their free parameters, and the helpers they are built from. Each copy stands in its own section with the
section variables in force at the original, so its arguments are the same. `test/DefEqCheck.lean` checks that every copy
is definitionally equal to the original. With Claude (Anthropic).
-/

namespace GoldbergRevisited

namespace Heptahedra

open Set MeasureTheory
open scoped Pointwise

section
/-- the real determinant of three vectors of space -/
noncomputable def rdet (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

end

section
variable (f₁ : Space) (f₂ : Space) (f₃ : Space) (E : Space) (o : Space)
/-- a point in the hexagon coordinates -/
def hexPt (x₁ x₂ x₃ t : ℝ) : Space := o + x₁ • f₁ + x₂ • f₂ + x₃ • f₃ + t • E

end

section
variable (f₁ : Space) (f₂ : Space) (f₃ : Space) (E : Space) (o : Space) (s : ℝ)
/-- **Goldberg's 7-I**: the prism, lateral vector `E`, over the type-1 pentagon cut from the centrally symmetric hexagon
`hexPt f₁ f₂ f₃ E o (±1/2) (±1/2) (±1/2) 0` by the segment from `(s, -1/2, -1/2)` to `(-s, 1/2, 1/2)` -/
def goldberg7I : Set Space :=
  convexHull ℝ {hexPt f₁ f₂ f₃ E o s (-1/2) (-1/2) 0, hexPt f₁ f₂ f₃ E o (1/2) (-1/2) (-1/2) 0,
    hexPt f₁ f₂ f₃ E o (1/2) (1/2) (-1/2) 0, hexPt f₁ f₂ f₃ E o (1/2) (1/2) (1/2) 0,
    hexPt f₁ f₂ f₃ E o (-s) (1/2) (1/2) 0,
    hexPt f₁ f₂ f₃ E o s (-1/2) (-1/2) 1, hexPt f₁ f₂ f₃ E o (1/2) (-1/2) (-1/2) 1,
    hexPt f₁ f₂ f₃ E o (1/2) (1/2) (-1/2) 1, hexPt f₁ f₂ f₃ E o (1/2) (1/2) (1/2) 1,
    hexPt f₁ f₂ f₃ E o (-s) (1/2) (1/2) 1}

end

section
variable (a : ℝ) (p : ℝ) (q : ℝ) (r : ℝ) (dx : ℝ) (L : ℝ)
/-- the corners of the prism over the splayed pentagon, lateral vector `(dx, 0, L)` -/
def splPts : Set Space :=
  {!₂[-p, q, 0], !₂[-a, 0, 0], !₂[a, 0, 0], !₂[p, q, 0], !₂[0, r, 0],
    !₂[-p + dx, q, L], !₂[-a + dx, 0, L], !₂[a + dx, 0, L], !₂[p + dx, q, L], !₂[dx, r, L]}

end

section
variable (a : ℝ) (p : ℝ) (q : ℝ) (r : ℝ) (dx : ℝ) (L : ℝ)
/-- **Goldberg's 7-I-s** (and the steep halves) on the splayed pentagon: the half of its prism below the plane
`z - L/2 = m (x - dx/2)` through the centre line along the mirror -/
def goldberg7Is (m : ℝ) : Set Space :=
  convexHull ℝ (splPts a p q r dx L) ∩ {z | inner ℝ (!₂[-m, 0, 1] : Space) z ≤ L / 2 - m * dx / 2}

end

section
/-- 2D cross product -/
def cr2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

end

section
/-- **strictly convex position** of five points, counter-clockwise: each point lies strictly to the left of every
side it is not on -/
def ConvexPos5 (A B C D E : ℝ × ℝ) : Prop :=
  0 < cr2 (B - A) (C - A) ∧ 0 < cr2 (B - A) (D - A) ∧ 0 < cr2 (B - A) (E - A) ∧
  0 < cr2 (C - B) (D - B) ∧ 0 < cr2 (C - B) (E - B) ∧ 0 < cr2 (C - B) (A - B) ∧
  0 < cr2 (D - C) (E - C) ∧ 0 < cr2 (D - C) (A - C) ∧ 0 < cr2 (D - C) (B - C) ∧
  0 < cr2 (E - D) (A - D) ∧ 0 < cr2 (E - D) (B - D) ∧ 0 < cr2 (E - D) (C - D) ∧
  0 < cr2 (A - E) (B - E) ∧ 0 < cr2 (A - E) (C - E) ∧ 0 < cr2 (A - E) (D - E)

end

section
/-- the corners of the type-2 pentagon in normal form -/
def t2A (a2 _b1 _b2 _l : ℝ) : ℝ × ℝ := (0, a2)

end

section
def t2B (_a2 b1 b2 _l : ℝ) : ℝ × ℝ := (b1, b2)

end

section
def t2C (a2 b1 b2 l : ℝ) : ℝ × ℝ := (b1 - l * (2 + b1), b2 + l * (a2 - b2))

end

section
def t2D (a2 _b1 _b2 _l : ℝ) : ℝ × ℝ := (-1, -a2)

end

section
def t2E (a2 b1 b2 l : ℝ) : ℝ × ℝ := (b1 - l * (2 + b1) + 1, -(b2 + l * (a2 - b2)))

end

section
/-- the point of `ℝ × ℝ` lifted to height `c` -/
noncomputable def liftP (c : ℝ) (p : ℝ × ℝ) : Space := !₂[p.1, p.2, c]

end

section
def t2S (a2 b1 b2 l : ℝ) : Set (ℝ × ℝ) := {t2A a2 b1 b2 l, t2B a2 b1 b2 l, t2C a2 b1 b2 l, t2D a2 b1 b2 l, t2E a2 b1 b2 l}

end

section
/-- **Goldberg's 7-II**: the right prism of height `H` over the type-2 pentagon in normal form -/
def goldberg7II (a2 b1 b2 l H : ℝ) : Set Space :=
  convexHull ℝ (liftP 0 '' t2S a2 b1 b2 l ∪ liftP H '' t2S a2 b1 b2 l)

end

section
variable {a2 : ℝ} {b1 : ℝ} {b2 : ℝ} {l : ℝ} (H : ℝ) {c : ℝ} {s : ℝ} {o1 : ℝ} {o2 : ℝ}
/-- **Goldberg's 7-II-s** (and, at the slopes through two corners, 7-II-s-0): the half of the prism of height `H` on the
symmetric type-2 pentagon below the plane `z - H/2 = k (y - x - 5/8)` through its 2-fold axis -/
def goldberg7IIs (k : ℝ) : Set Space :=
  goldberg7II (3/8) (-1/4) (5/8) (1/2) H ∩ {z | inner ℝ (!₂[k, -k, 1] : Space) z ≤ H / 2 - 5 / 8 * k}

end

section
/-- **the inclined 7-II prism**: bottom the pentagon at height 0, top the pentagon moved by `(κ₁ H, κ₂ H, H)` -/
def goldberg7IIi (a2 b1 b2 l H κ₁ κ₂ : ℝ) : Set Space :=
  convexHull ℝ (liftP 0 '' t2S a2 b1 b2 l ∪ (fun p : ℝ × ℝ => !₂[p.1 + κ₁ * H, p.2 + κ₂ * H, H]) '' t2S a2 b1 b2 l)

end

section
/-- `sqrt 3` -/
noncomputable def sq3 : ℝ := Real.sqrt 3

end

section
variable (e : ℝ) (h : ℝ)
/-- the ten corners of the right prism on the type-3 pentagon -/
def t3Pts : Set Space :=
  {!₂[0, 0, 0], !₂[e/2 - 1, -sq3*e/2, 0], !₂[-1/2, -sq3/2, 0], !₂[1/2, -sq3/2, 0], !₂[e/2 + 1/2, sq3*e/2 - sq3/2, 0],
    !₂[0, 0, h], !₂[e/2 - 1, -sq3*e/2, h], !₂[-1/2, -sq3/2, h], !₂[1/2, -sq3/2, h], !₂[e/2 + 1/2, sq3*e/2 - sq3/2, h]}

end

section
variable (e : ℝ) (h : ℝ)
/-- **the right prism on the type-3 pentagon** -/
def t3 : Set Space := convexHull ℝ (t3Pts e h)

end

section
variable (e : ℝ) (h : ℝ)
/-- **Goldberg's 7-III** (right prisms): the right prism of height `h` on the type-3 pentagon in normal form -/
def goldberg7III : Set Space := t3 e h

end

section
variable (e : ℝ) (h : ℝ)
/-- the corners of the right prism on the type-3 pentagon with `A = 0`, turned and scaled by `(c1, c2)` -/
def t3CPts (c1 c2 : ℝ) : Set Space :=
  {!₂[0, 0, 0], !₂[c1*e/2 - c1 + sq3*c2*e/2, -sq3*c1*e/2 + c2*e/2 - c2, 0], !₂[-c1/2 + sq3*c2/2, -sq3*c1/2 - c2/2, 0], !₂[c1/2 + sq3*c2/2, -sq3*c1/2 + c2/2, 0], !₂[c1*e/2 + c1/2 - sq3*c2*e/2 + sq3*c2/2, sq3*c1*e/2 - sq3*c1/2 + c2*e/2 + c2/2, 0],
    !₂[0, 0, h], !₂[c1*e/2 - c1 + sq3*c2*e/2, -sq3*c1*e/2 + c2*e/2 - c2, h], !₂[-c1/2 + sq3*c2/2, -sq3*c1/2 - c2/2, h], !₂[c1/2 + sq3*c2/2, -sq3*c1/2 + c2/2, h], !₂[c1*e/2 + c1/2 - sq3*c2*e/2 + sq3*c2/2, sq3*c1*e/2 - sq3*c1/2 + c2*e/2 + c2/2, h]}

end

section
variable (h : ℝ)
/-- **Goldberg's 7-III-s** (and, at `m = ± 2h/3` or `m = ± h`, 7-III-s-0): the half of the symmetric prism (`e = 1/2`)
below the plane `z - h/2 = m x` through its 2-fold axis -/
def goldberg7IIIs (m : ℝ) : Set Space :=
  t3 (1 / 2) h ∩ {z | inner ℝ (!₂[-m, 0, 1] : Space) z ≤ h / 2}

end

section
variable (b1 : ℝ) (b2 : ℝ) (h : ℝ)
/-- the ten corners of the right prism on the type-4 pentagon -/
def t4Pts : Set Space :=
  {!₂[0, 0, 0], !₂[b1, b2, 0], !₂[1, 0, 0], !₂[b2 + 1, 1 - b1, 0], !₂[-b2, b1, 0],
    !₂[0, 0, h], !₂[b1, b2, h], !₂[1, 0, h], !₂[b2 + 1, 1 - b1, h], !₂[-b2, b1, h]}

end

section
variable (b1 : ℝ) (b2 : ℝ) (h : ℝ)
/-- **the right prism on the type-4 pentagon** -/
def t4 : Set Space := convexHull ℝ (t4Pts b1 b2 h)

end

section
variable (b1 : ℝ) (b2 : ℝ) (h : ℝ)
/-- **Goldberg's 7-IV** (right prism, normal form) -/
def goldberg7IV : Set Space := t4 b1 b2 h

end

section
variable (b1 : ℝ) (b2 : ℝ) (h : ℝ)
/-- the corners of the right prism on the type-4 pentagon with `A = 0`, `C = (c1, c2)`, `B = (c1 b1 - c2 b2, c2 b1 + c1 b2)`:
`D = C + R(-90)(B - C)`, `E = R(90) B` -/
def t4CPts (c1 c2 : ℝ) : Set Space :=
  {!₂[0, 0, 0], !₂[c1 * b1 - c2 * b2, c2 * b1 + c1 * b2, 0], !₂[c1, c2, 0],
    !₂[c1 + (c2 * b1 + c1 * b2 - c2), c2 - (c1 * b1 - c2 * b2 - c1), 0], !₂[-(c2 * b1 + c1 * b2), c1 * b1 - c2 * b2, 0],
    !₂[0, 0, h], !₂[c1 * b1 - c2 * b2, c2 * b1 + c1 * b2, h], !₂[c1, c2, h],
    !₂[c1 + (c2 * b1 + c1 * b2 - c2), c2 - (c1 * b1 - c2 * b2 - c1), h], !₂[-(c2 * b1 + c1 * b2), c1 * b1 - c2 * b2, h]}

end

section
variable {b1 : ℝ} (b2 : ℝ) (h : ℝ)
/-- **Goldberg's 7-IV-s**: the half of the symmetric prism (`b1 = 1/2`) below the plane `z - h/2 = m (x - 1/2)` through
its 2-fold axis -/
def goldberg7IVs (m : ℝ) : Set Space :=
  t4 (1 / 2) b2 h ∩ {z | inner ℝ (!₂[-m, 0, 1] : Space) z ≤ h / 2 - m / 2}

end

section
variable (c1 : ℝ) (c2 : ℝ) (h : ℝ)
/-- the ten corners of the right prism on the type-5 pentagon -/
def t5Pts : Set Space :=
  {!₂[0, 0, 0], !₂[1/2, -sq3/2, 0], !₂[c1, c2, 0], !₂[3*c1/2 - sq3*c2/2 - 1, sq3*c1/2 + 3*c2/2, 0], !₂[1, 0, 0],
    !₂[0, 0, h], !₂[1/2, -sq3/2, h], !₂[c1, c2, h], !₂[3*c1/2 - sq3*c2/2 - 1, sq3*c1/2 + 3*c2/2, h], !₂[1, 0, h]}

end

section
variable (c1 : ℝ) (c2 : ℝ) (h : ℝ)
/-- **the right prism on the type-5 pentagon** -/
def t5 : Set Space := convexHull ℝ (t5Pts c1 c2 h)

end

section
variable (c1 : ℝ) (c2 : ℝ) (h : ℝ)
/-- **Goldberg's 7-V** (right prisms): the right prism of height `h` on the type-5 pentagon in normal form -/
def goldberg7V : Set Space := t5 c1 c2 h

end

section
/-- the corners of the type-6 pentagon `P` and of its turned copy `Q` (frame of the tiling) -/
def t6A (t : ℝ) : ℝ × ℝ := (2*t^5 - 28*t^3 + 2*t, t^6 - 15*t^4 - 49*t^2 - 1)

end

section
def t6B (t : ℝ) : ℝ × ℝ := (-2*t^5 + 28*t^3 - 2*t, -3*t^6 - 55*t^4 - 21*t^2 - 1)

end

section
def t6C (t : ℝ) : ℝ × ℝ := (-2*t^5 + 28*t^3 - 2*t, -t^6 - 17*t^4 + 17*t^2 + 1)

end

section
def t6D (t : ℝ) : ℝ × ℝ := (-6*t^5 - 44*t^3 - 6*t, t^6 + 17*t^4 - 17*t^2 - 1)

end

section
def t6E (t : ℝ) : ℝ × ℝ := (-18*t^5 - 52*t^3 - 2*t, -3*t^6 - 7*t^4 - 37*t^2 - 1)

end

section
def t6S (t : ℝ) : Set (ℝ × ℝ) := {t6A t, t6B t, t6C t, t6D t, t6E t}

end

section
/-- **Goldberg's 7-VI**: the right prism of height `H` over the type-6 pentagon -/
def goldberg7VI (t H : ℝ) : Set Space := convexHull ℝ (liftP 0 '' t6S t ∪ liftP H '' t6S t)

end

section
/-- the corners of the type-7 pentagon `P` and of its turned copy `Q` (frame of the tiling) -/
def t7A (t : ℝ) : ℝ × ℝ := (t^6 - 29*t^4 + 3*t^2 + 1, -t^7 - 15*t^5 - 11*t^3 + 3*t)

end

section
def t7B (t : ℝ) : ℝ × ℝ := (7*t^6 - 19*t^4 + 5*t^2 - 1, t^7 - 9*t^5 - 5*t^3 + 5*t)

end

section
def t7C (t : ℝ) : ℝ × ℝ := (-3*t^6 - 25*t^4 + 7*t^2 - 3, -t^7 + t^5 + 5*t^3 + 3*t)

end

section
def t7D (t : ℝ) : ℝ × ℝ := (-t^6 - 35*t^4 - 3*t^2 - 1, t^7 + 15*t^5 + 11*t^3 - 3*t)

end

section
def t7E (t : ℝ) : ℝ × ℝ := (-t^6 - 19*t^4 + 13*t^2 - 1, t^7 - t^5 - 5*t^3 - 3*t)

end

section
def t7S (t : ℝ) : Set (ℝ × ℝ) := {t7A t, t7B t, t7C t, t7D t, t7E t}

end

section
/-- **Goldberg's 7-VII**: the right prism of height `H` over the type-7 pentagon -/
def goldberg7VII (t H : ℝ) : Set Space := convexHull ℝ (liftP 0 '' t7S t ∪ liftP H '' t7S t)

end

section
/-- the corners of the type-8 pentagon `P` and of its mirror copy `Q` (frame of the tiling, anticlockwise) -/
def t8A (t : ℝ) : ℝ × ℝ := (t^4 - 12*t^2 + 3, -6*t^3 - 6*t)

end

section
def t8B (t : ℝ) : ℝ × ℝ := (-t^4 - 8*t^2 + 9, 2*t^3 + 2*t)

end

section
def t8C (t : ℝ) : ℝ × ℝ := (t^4 + 4*t^2 + 3, 2*t^3 + 18*t)

end

section
def t8D (t : ℝ) : ℝ × ℝ := (-t^4 - 4*t^2 - 3, -2*t^3 + 14*t)

end

section
def t8E (t : ℝ) : ℝ × ℝ := (-t^4 - 20*t^2 - 3, -2*t^3 - 2*t)

end

section
def t8S (t : ℝ) : Set (ℝ × ℝ) := {t8A t, t8B t, t8C t, t8D t, t8E t}

end

section
/-- **Goldberg's 7-VIII**: the right prism of height `H` over the type-8 pentagon -/
def goldberg7VIII (t H : ℝ) : Set Space := convexHull ℝ (liftP 0 '' t8S t ∪ liftP H '' t8S t)

end

section
/-- the corners of the six pentagons of a cell (frame of the tiling, scaled to polynomials) -/
def t9P0A (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 3*w^8 + 8*w^7 - 2*w^6 + 12*w^5 + 2*w^4 + 8*w^3 + 3*w^2 + 2*w + 1, 0)

end

section
def t9P0B (w : ℝ) : ℝ × ℝ := (6*w^9 - 8*w^8 - 8*w^7 - 8*w^6 - 28*w^5 + 8*w^4 - 8*w^3 + 8*w^2 + 6*w, -4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w)

end

section
def t9P0C (w : ℝ) : ℝ × ℝ := (8*w^9 + 8*w^8 + 8*w^6 - 16*w^5 - 8*w^4 - 8*w^2 + 8*w, w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1)

end

section
def t9P0D (w : ℝ) : ℝ × ℝ := (0, -w^10 + 2*w^9 - 3*w^8 + 8*w^7 - 2*w^6 + 12*w^5 + 2*w^4 + 8*w^3 + 3*w^2 + 2*w + 1)

end

section
def t9P0E (w : ℝ) : ℝ × ℝ := (0, 0)

end

section
def t9P1A (w : ℝ) : ℝ × ℝ := (0, w^10 - 2*w^9 + 3*w^8 - 8*w^7 + 2*w^6 - 12*w^5 - 2*w^4 - 8*w^3 - 3*w^2 - 2*w - 1)

end

section
def t9P1B (w : ℝ) : ℝ × ℝ := (-4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w, -6*w^9 + 8*w^8 + 8*w^7 + 8*w^6 + 28*w^5 - 8*w^4 + 8*w^3 - 8*w^2 - 6*w)

end

section
def t9P1C (w : ℝ) : ℝ × ℝ := (w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)

end

section
def t9P1D (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 3*w^8 + 8*w^7 - 2*w^6 + 12*w^5 + 2*w^4 + 8*w^3 + 3*w^2 + 2*w + 1, 0)

end

section
def t9P1E (w : ℝ) : ℝ × ℝ := (0, 0)

end

section
def t9P2A (w : ℝ) : ℝ × ℝ := (10*w^9 - 16*w^8 - 8*w^7 - 16*w^6 - 36*w^5 + 16*w^4 - 8*w^3 + 16*w^2 + 10*w, w^10 - 6*w^9 - 21*w^8 + 8*w^7 - 22*w^6 + 28*w^5 + 22*w^4 + 8*w^3 + 21*w^2 - 6*w - 1)

end

section
def t9P2E (w : ℝ) : ℝ × ℝ := (6*w^9 - 8*w^8 - 8*w^7 - 8*w^6 - 28*w^5 + 8*w^4 - 8*w^3 + 8*w^2 + 6*w, -4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w)

end

section
def t9P2D (w : ℝ) : ℝ × ℝ := (w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)

end

section
def t9P2C (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 19*w^8 - 8*w^7 - 18*w^6 - 20*w^5 + 18*w^4 - 8*w^3 + 19*w^2 + 2*w + 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)

end

section
def t9P2B (w : ℝ) : ℝ × ℝ := (10*w^9 - 16*w^8 - 8*w^7 - 16*w^6 - 36*w^5 + 16*w^4 - 8*w^3 + 16*w^2 + 10*w, -10*w^9 - 24*w^8 - 8*w^7 - 24*w^6 + 4*w^5 + 24*w^4 - 8*w^3 + 24*w^2 - 10*w)

end

section
def t9P3A (w : ℝ) : ℝ × ℝ := (w^10 + 12*w^9 + 3*w^8 - 16*w^7 + 2*w^6 - 56*w^5 - 2*w^4 - 16*w^3 - 3*w^2 + 12*w - 1, w^10 - 29*w^8 - 30*w^6 + 30*w^4 + 29*w^2 - 1)

end

section
def t9P3B (w : ℝ) : ℝ × ℝ := (8*w^9 + 8*w^8 + 8*w^6 - 16*w^5 - 8*w^4 - 8*w^2 + 8*w, w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1)

end

section
def t9P3C (w : ℝ) : ℝ × ℝ := (6*w^9 - 8*w^8 - 8*w^7 - 8*w^6 - 28*w^5 + 8*w^4 - 8*w^3 + 8*w^2 + 6*w, -4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w)

end

section
def t9P3D (w : ℝ) : ℝ × ℝ := (14*w^9 - 8*w^7 - 44*w^5 - 8*w^3 + 14*w, 2*w^10 - 2*w^9 - 26*w^8 - 8*w^7 - 28*w^6 - 12*w^5 + 28*w^4 - 8*w^3 + 26*w^2 - 2*w - 2)

end

section
def t9P3E (w : ℝ) : ℝ × ℝ := (14*w^9 - 8*w^7 - 44*w^5 - 8*w^3 + 14*w, w^10 - 29*w^8 - 30*w^6 + 30*w^4 + 29*w^2 - 1)

end

section
def t9P4A (w : ℝ) : ℝ × ℝ := (-4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w, -w^10 - 10*w^9 + 5*w^8 - 8*w^7 + 6*w^6 + 4*w^5 - 6*w^4 - 8*w^3 - 5*w^2 - 10*w + 1)

end

section
def t9P4E (w : ℝ) : ℝ × ℝ := (-24*w^8 - 24*w^6 + 24*w^4 + 24*w^2, -12*w^9 + 24*w^5 - 12*w)

end

section
def t9P4D (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 19*w^8 - 8*w^7 - 18*w^6 - 20*w^5 + 18*w^4 - 8*w^3 + 19*w^2 + 2*w + 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)

end

section
def t9P4C (w : ℝ) : ℝ × ℝ := (w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)

end

section
def t9P4B (w : ℝ) : ℝ × ℝ := (-4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w, -6*w^9 + 8*w^8 + 8*w^7 + 8*w^6 + 28*w^5 - 8*w^4 + 8*w^3 - 8*w^2 - 6*w)

end

section
def t9P5A (w : ℝ) : ℝ × ℝ := (6*w^9 - 32*w^8 - 8*w^7 - 32*w^6 - 28*w^5 + 32*w^4 - 8*w^3 + 32*w^2 + 6*w, -w^10 - 14*w^9 - 19*w^8 + 8*w^7 - 18*w^6 + 44*w^5 + 18*w^4 + 8*w^3 + 19*w^2 - 14*w + 1)

end

section
def t9P5B (w : ℝ) : ℝ × ℝ := (10*w^9 - 16*w^8 - 8*w^7 - 16*w^6 - 36*w^5 + 16*w^4 - 8*w^3 + 16*w^2 + 10*w, -10*w^9 - 24*w^8 - 8*w^7 - 24*w^6 + 4*w^5 + 24*w^4 - 8*w^3 + 24*w^2 - 10*w)

end

section
def t9P5C (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 19*w^8 - 8*w^7 - 18*w^6 - 20*w^5 + 18*w^4 - 8*w^3 + 19*w^2 + 2*w + 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)

end

section
def t9P5D (w : ℝ) : ℝ × ℝ := (w^10 + 4*w^9 - 29*w^8 - 16*w^7 - 30*w^6 - 40*w^5 + 30*w^4 - 16*w^3 + 29*w^2 + 4*w - 1, -16*w^9 - 16*w^8 - 16*w^6 + 32*w^5 + 16*w^4 + 16*w^2 - 16*w)

end

section
def t9P5E (w : ℝ) : ℝ × ℝ := (6*w^9 - 32*w^8 - 8*w^7 - 32*w^6 - 28*w^5 + 32*w^4 - 8*w^3 + 32*w^2 + 6*w, -16*w^9 - 16*w^8 - 16*w^6 + 32*w^5 + 16*w^4 + 16*w^2 - 16*w)

end

section
/-- the corner sets, each listed counter-clockwise -/
def t9S (w : ℝ) (k : Fin 6) : Set (ℝ × ℝ) := ![{t9P0A w, t9P0B w, t9P0C w, t9P0D w, t9P0E w}, {t9P1A w, t9P1B w, t9P1C w, t9P1D w, t9P1E w}, {t9P2A w, t9P2E w, t9P2D w, t9P2C w, t9P2B w}, {t9P3A w, t9P3B w, t9P3C w, t9P3D w, t9P3E w}, {t9P4A w, t9P4E w, t9P4D w, t9P4C w, t9P4B w}, {t9P5A w, t9P5B w, t9P5C w, t9P5D w, t9P5E w}] k

end

section
/-- **Goldberg's 7-IX**: the right prism of height `H` over the James pentagon -/
def goldberg7IX (w H : ℝ) : Set Space := convexHull ℝ (liftP 0 '' t9S w 0 ∪ liftP H '' t9S w 0)

end

section
/-- **Goldberg's 7-IX-s** (and, at `m = ± H/2`, `± H`, 7-IX-s-0): the half of the right prism of height `H` on the
symmetric James pentagon below the plane `z - H/2 = m x` through its 2-fold axis -/
def goldberg7IXs (H m : ℝ) : Set Space := goldberg7Is (1 / 2) 1 (1 / 2) (3 / 2) 0 H m

end

section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
/-- the ten corners of the pentagonal prism -/
def houseQpts : Set Space :=
  {!₂[w, 0, 0], !₂[w, b, 0], !₂[0, b + c, 0], !₂[-w, b, 0], !₂[-w, 0, 0], !₂[w + dx, 0, L], !₂[w + dx, b, L],
    !₂[dx, b + c, L], !₂[-w + dx, b, L], !₂[-w + dx, 0, L]}

end

section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
/-- **Goldberg's 7-X** (for `m w > L / 2`, the plane meeting the two ends of the prism): the half of the house prism
below the plane `z - L/2 = m (x - dx/2)` through its axis (for `0 < m w < L / 2` the plane meets the five lateral
edges and the half is a truncated pentagonal prism, Goldberg's 7-I-s for this Type 1 pentagon) -/
def goldberg7X (m : ℝ) : Set Space :=
  convexHull ℝ (houseQpts w b c L dx) ∩ {z | inner ℝ (!₂[-m, 0, 1] : Space) z ≤ L / 2 - m * dx / 2}

end

section
/-- **Goldberg's 7-X-0** (our reconstruction): the half of the right prism of height `2u` over the pentagon
`(-s, 0)`, `(s, 0)`, `(2s, t)`, `(0, 3t)`, `(-2s, t)` by the plane through its 2-fold axis and the corners `(-s, 0, 0)`,
`(s, 0, 2u)` -/
def goldberg7X0 (s t u : ℝ) : Set Space :=
  convexHull ℝ {!₂[-s, 0, 0], !₂[-(2 * s), t, 0], !₂[-s, 2 * t, 0], !₂[s, 0, 2 * u], !₂[-s, 0, 2 * u],
    !₂[0, 3 * t, 2 * u], !₂[s, 2 * t, 2 * u], !₂[-(2 * s), t, 2 * u], !₂[0, 3 * t, u]}

end

section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
/-- the twelve corners of the hexagonal prism -/
def hexPts : Set Space :=
  {!₂[0, b + c, 0], !₂[w, b, 0], !₂[w, -b, 0], !₂[0, -(b + c), 0], !₂[-w, -b, 0], !₂[-w, b, 0],
    !₂[dx, b + c, L], !₂[w + dx, b, L], !₂[w + dx, -b, L], !₂[dx, -(b + c), L], !₂[-w + dx, -b, L],
    !₂[-w + dx, b, L]}

end

section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
/-- the hexagonal prism over `(0, ±(b + c))`, `(±w, ±b)` with lateral vector `(dx, 0, L)` -/
def hexQ : Set Space := convexHull ℝ (hexPts w b c L dx)

end

section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
/-- **Goldberg's 7-XI**: the half of the hexagonal prism cut by the plane through the bottom edge at `x = -w` and the
top edge at `x = w + dx` (the half holding the top face) -/
def goldberg7XI : Set Space := hexQ w b c L dx ∩ {z | inner ℝ (!₂[L, 0, -(2 * w + dx)] : Space) z ≤ -(w * L)}

end

section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ)
/-- **Goldberg's 7-XII** (`0 < t < b`) and **7-XII-0** (`t = b`): the half of the right hexagonal prism cut by the plane
through `(±w, -t, 0)` and `(±w, t, L)` -/
def goldberg7XII (t : ℝ) : Set Space := hexQ w b c L 0 ∩ {z | inner ℝ (!₂[0, L, -(2 * t)] : Space) z ≤ -(t * L)}

end

section
variable (H : ℝ) (u : ℝ) (t : ℝ)
/-- the corners of the third of the skewed double bee-cell -/
def beePts : Set Space :=
  {!₂[0, 0, H + u], !₂[0, 0, -t], !₂[1/2, sq3/2, H], !₂[1/2, sq3/2, t],
    !₂[-1/2, sq3/2, H - u], !₂[-1/2, sq3/2, 0], !₂[-1, 0, H], !₂[-1, 0, t]}

end

section
variable (H : ℝ) (u : ℝ) (t : ℝ)
/-- **the third of the skewed double bee-cell** -/
def bee : Set Space := convexHull ℝ (beePts H u t)

end

section
variable (H : ℝ) (u : ℝ) (t : ℝ)
/-- **Goldberg's 7-XIII**: a third of the skewed double bee-cell (prism height `H`, cap slopes `u` above, `t` below) -/
def goldberg7XIII : Set Space := bee H u t

end

section
variable (H : ℝ) (u : ℝ) {t : ℝ}
/-- **Goldberg's 7-XIII-0**: 7-XIII with the lower cap slope equal to the height (`t = H`) -/
def goldberg7XIII0 : Set Space := bee H u H

end

section
variable (g : ℝ)
/-- the eight corners of the augmented diamond-seven -/
def augPts : Set Space :=
  {!₂[-1, -(g / 2), 0], !₂[1, -(g / 2), 0], !₂[-1, g / 2, 0], !₂[1, g / 2, 0],
    !₂[0, (1 + g) / 2, 0], !₂[0, -((1 + g) / 2), 0], !₂[0, 1 + g / 2, 1], !₂[0, -(1 + g / 2), 1]}

end

section
variable (g : ℝ)
/-- **the augmented diamond-seven** (Goldberg's 7-XIV; `g = 0` is the diamond-seven 7-XIV-0) -/
def augDS : Set Space := convexHull ℝ (augPts g)

end

section
variable (g : ℝ)
/-- **Goldberg's 7-XIV** -/
def goldberg7XIV : Set Space := augDS g

end

section
/-- **Goldberg's 7-XIV-0**, the diamond-seven (its corners) -/
def goldberg7XIV0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[0, 1 / 2, 0], !₂[0, -1 / 2, 0], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, -1, 1]}

end

section
variable (A : ℝ) (B : ℝ) (h : ℝ) (L : ℝ)
/-- the corners of the rhombic honeycomb cell -/
def rhPts : Set Space :=
  {!₂[A, 0, 0], !₂[0, -B, 0], !₂[0, B, 0], !₂[-A, 0, 0], !₂[A, 0, L], !₂[0, -B, L], !₂[0, B, L], !₂[-A, 0, L],
    !₂[A / 2, -(B / 2), L + h], !₂[-(A / 2), B / 2, L + h], !₂[A / 2, B / 2, L + h], !₂[-(A / 2), -(B / 2), L + h],
    !₂[0, 0, L + 2 * h]}

end

section
variable (A : ℝ) (B : ℝ) (h : ℝ) (L : ℝ)
/-- **the rhombic honeycomb cell** -/
def rhCell : Set Space := convexHull ℝ (rhPts A B h L)

end

section
variable (A : ℝ) (B : ℝ) (h : ℝ) (L : ℝ)
/-- **Goldberg's 7-XV** (`L > 0`) **and 7-XV-0** (`L = 0`): the half `x ≤ 0` of the rhombic honeycomb cell -/
def goldberg7XV : Set Space := rhCell A B h L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

end

section
/-- the parallelepiped with corner `o` and edges `a`, `b`, `e` -/
def ppd (o a b e : Space) : Set Space :=
  convexHull ℝ {o, o + a, o + a + b, o + b, o + e, o + a + e, o + a + b + e, o + b + e}

end

section
/-- its centre -/
noncomputable def ppdCentre (o a b e : Space) : Space := o + (1 / 2 : ℝ) • (a + b + e)

end

section
/-- **7-XVI**: the half of a parallelepiped on one side of a plane through its centre -/
def goldberg7XVI (o a b e n : Space) : Set Space :=
  ppd o a b e ∩ {z | inner ℝ n (z - ppdCentre o a b e) ≤ 0}

end

section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
/-- the corners of the unsymmetric rhombic dodecahedral cell -/
def t18gPts : Set Space :=
  {!₂[0, 0, H + a], !₂[0, 0, -a], !₂[p, 0, 0], !₂[p, 0, H], !₂[-p, 0, 0], !₂[-p, 0, H],
    !₂[0, q, 0], !₂[0, q, H], !₂[0, -q, 0], !₂[0, -q, H], !₂[p / 2, q / 2, H + u], !₂[p / 2, q / 2, u - a],
    !₂[-p / 2, -q / 2, H + u], !₂[-p / 2, -q / 2, u - a], !₂[p / 2, -q / 2, H + a - u], !₂[p / 2, -q / 2, -u],
    !₂[-p / 2, q / 2, H + a - u], !₂[-p / 2, q / 2, -u]}

end

section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
/-- **the unsymmetric rhombic dodecahedral cell** -/
def t18gen : Set Space := convexHull ℝ (t18gPts p q H a u)

end

section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
/-- the quadrant cut off by the planes through the axis and the lateral edges -/
def quad18 : Set Space := {z | 0 ≤ z 0 ∧ 0 ≤ z 1}

end

section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
/-- **Goldberg's 7-XVIII**: a quarter of the unsymmetric rhombic dodecahedral cell -/
def goldberg7XVIII : Set Space := t18gen p q H a u ∩ quad18

end

section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
/-- **Goldberg's 7-XVIII-0**: 7-XVIII with lateral edges of length `0` -/
def goldberg7XVIII0 (p q a u : ℝ) : Set Space := goldberg7XVIII p q 0 a u

end

section
variable (a : ℝ) (g₁ : ℝ) (g₂ : ℝ)
/-- the twelve corners of the crossed gabled cell -/
def gabPts : Set Space :=
  {!₂[1, 1, a], !₂[1, -1, a], !₂[-1, 1, a], !₂[-1, -1, a], !₂[1, 1, -a], !₂[1, -1, -a], !₂[-1, 1, -a],
    !₂[-1, -1, -a], !₂[1, 0, a + g₁], !₂[-1, 0, a + g₁], !₂[0, 1, -a - g₂], !₂[0, -1, -a - g₂]}

end

section
variable (a : ℝ) (g₁ : ℝ) (g₂ : ℝ)
/-- **the crossed gabled square cell** -/
def gab : Set Space := convexHull ℝ (gabPts a g₁ g₂)

end

section
variable (a : ℝ) (g₁ : ℝ) (g₂ : ℝ)
/-- **Goldberg's 7-XIX**: the half of the crossed gabled cell by the plane `x + y = 0` through the lateral edges at
`(1, -1)` and `(-1, 1)` -/
def goldberg7XIX : Set Space := gab a g₁ g₂ ∩ {z | inner ℝ (!₂[1, 1, 0] : Space) z ≤ 0}

end

section
variable (a : ℝ) (b : ℝ) (h : ℝ) (L : ℝ)
/-- the thirteen corners of the cell -/
def cellPts : Set Space :=
  {!₂[a, b, 0], !₂[a, -b, 0], !₂[-a, b, 0], !₂[-a, -b, 0], !₂[a, b, L], !₂[a, -b, L], !₂[-a, b, L], !₂[-a, -b, L],
    !₂[a, 0, L + h], !₂[-a, 0, L + h], !₂[0, b, L + h], !₂[0, -b, L + h], !₂[0, 0, L + 2 * h]}

end

section
variable (a : ℝ) (b : ℝ) (h : ℝ) (L : ℝ)
/-- **the rectangular honeycomb cell** -/
def cell : Set Space := convexHull ℝ (cellPts a b h L)

end

section
variable (a : ℝ) (b : ℝ) (h : ℝ) (L : ℝ)
/-- **Goldberg's 7-XX** (`L > 0`) **and 7-XX-0** (`L = 0`): the half of the rectangular honeycomb cell by the plane
`x = 0` through its axis, parallel to the lateral faces `x = ±a` -/
def goldberg7XX : Set Space := cell a b h L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

end

section
/-- **Goldberg's 7-XXI**: the part of the truncated octahedron in the cone `x ≥ y`, `x ≥ z`, `y + z ≥ 0` (its corners) -/
def goldberg7XXI : Set Space :=
  convexHull ℝ {!₂[2, 1, 0], !₂[2, 0, 1], !₂[2, 1 / 2, -1 / 2], !₂[2, -1 / 2, 1 / 2], !₂[3 / 2, 3 / 2, 0], !₂[3 / 2, 0, 3 / 2], !₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[0, 0, 0]}

end

section
/-- the corners of the truncated octahedron -/
def toPts : Set Space :=
  {!₂[2, 1, 0], !₂[2, 0, 1], !₂[2, 0, -1], !₂[2, -1, 0], !₂[-2, 1, 0], !₂[-2, 0, 1], !₂[-2, 0, -1], !₂[-2, -1, 0], !₂[1, 2, 0], !₂[0, 2, 1], !₂[0, 2, -1], !₂[-1, 2, 0], !₂[1, -2, 0], !₂[0, -2, 1], !₂[0, -2, -1], !₂[-1, -2, 0], !₂[1, 0, 2], !₂[0, 1, 2], !₂[0, -1, 2], !₂[-1, 0, 2], !₂[1, 0, -2], !₂[0, 1, -2], !₂[0, -1, -2], !₂[-1, 0, -2]}

end

section
/-- **the truncated octahedron** -/
def truncOct : Set Space := convexHull ℝ toPts

end

section
/-- the wedge: `z ≥ 0`, between the directions `(1, t)` and `(-t, 1)` -/
def wedge22 (t : ℝ) : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[0, 0, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-t, 1, 0] : Space) z} ∩
    {z | 0 ≤ inner ℝ (!₂[1, t, 0] : Space) z}

end

section
variable (t : ℝ)
/-- **Goldberg's 7-XXII** (`1/2 < t < 2`; `t = 1/2` is 7-XXII-0): the part of the truncated octahedron in the wedge -/
def goldberg7XXII : Set Space := truncOct ∩ wedge22 t

end

section
/-- **Goldberg's 7-XXII-0**: the part of the truncated octahedron in `z ≥ 0` between the half-planes through the
`z`-axis in the directions `(1, 1/2)` and `(-1/2, 1)` (its corners) -/
def goldberg7XXII0 : Set Space :=
  convexHull ℝ {!₂[2, 1, 0], !₂[1, 2, 0], !₂[0, 2, 1], !₂[-1, 2, 0], !₂[0, 1, 2], !₂[2 / 3, 1 / 3, 2], !₂[-1 / 3, 2 / 3, 2], !₂[0, 0, 2], !₂[0, 0, 0]}

end

section
/-- **Goldberg's 7-XXIII**: the part `z ≤ 1/2` of 7-XXIV (its corners) -/
def goldberg7XXIII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[0, 1 / 2, 0], !₂[0, -1 / 2, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[0, 3 / 4, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, -3 / 4, 1 / 2], !₂[-3 / 4, 0, 1 / 2]}

end

section
/-- **Goldberg's 7-XXIV**: the half `x ≤ 0` of the ten-of-diamonds (its corners) -/
def goldberg7XXIV : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[0, 1 / 2, 0], !₂[0, -1 / 2, 0], !₂[0, 1, 1], !₂[0, -1, 1], !₂[-1 / 2, 0, 1]}

end

section
/-- **Goldberg's 7-XXV**: the half `x + t y ≤ 0` of the diamond-seven -/
def goldberg7XXV (t : ℝ) : Set Space := goldberg7XIV0 ∩ {z | inner ℝ (!₂[1, t, 0] : Space) z ≤ 0}

end

section
variable (g : ℝ)
/-- **Goldberg's 7-XXVI**: the half of 7-XIV by the plane `x + t y = 0` through its axis -/
def goldberg7XXVI (t : ℝ) : Set Space := augDS g ∩ {z | inner ℝ (!₂[1, t, 0] : Space) z ≤ 0}

end

section
variable (f : ℝ) (g : ℝ)
/-- the corners of the pinwheel piece of height `H` -/
def pinHPts (H : ℝ) : Set Space :=
  {!₂[1 - 2 * f, 1, -H], !₂[1, 2 * f - 1, -H], !₂[0, 0, 0], !₂[1, 1, 0], !₂[1, 1 - 2 * f, H],
    !₂[1, 1, -H - g], !₂[1 - 2 * f, 1, -H - g], !₂[1, 2 * f - 1, -H - g], !₂[0, 0, -H - g]}

end

section
variable (f : ℝ) (g : ℝ)
/-- **the pinwheel piece of height `H`**, with the quadrilateral prism of length `g` under its base -/
def pinH (H : ℝ) : Set Space := convexHull ℝ (pinHPts f g H)

end

section
variable (f : ℝ) {g : ℝ}
/-- **Goldberg's 7-XXVII**: an eighth of the square prism `[-1,1]^2 x [-H, H]` (pinwheel at fraction `f`) -/
def goldberg7XXVII (H : ℝ) : Set Space := pinH f 0 H

end

section
variable (f : ℝ) (g : ℝ)
/-- **Goldberg's 7-XXVII-1**: 7-XXVII with the quadrilateral prism of length `g` added under its base -/
def goldberg7XXVII1 (H : ℝ) : Set Space := pinH f g H

end

section
variable (f : ℝ) (g : ℝ)
/-- the corners of the hexagonal pinwheel piece of height `H` -/
def pin6HPts (H : ℝ) : Set Space :=
  {!₂[1 - f / 2, sq3 * f / 2, -H], !₂[1 / 2 + f / 2, -(sq3 / 2) + sq3 * f / 2, -H], !₂[0, 0, 0], !₂[1, 0, 0],
    !₂[1 - f / 2, -(sq3 * f / 2), H], !₂[1, 0, -H - g], !₂[1 - f / 2, sq3 * f / 2, -H - g],
    !₂[1 / 2 + f / 2, -(sq3 / 2) + sq3 * f / 2, -H - g], !₂[0, 0, -H - g]}

end

section
variable (f : ℝ) (g : ℝ)
/-- **the hexagonal pinwheel piece of height `H`**, with the quadrilateral prism of length `g` under its base -/
def pin6H (H : ℝ) : Set Space := convexHull ℝ (pin6HPts f g H)

end

section
variable (f : ℝ) {g : ℝ}
/-- **Goldberg's 7-XXVIII**: a twelfth of the regular hexagonal prism (circumradius 1, height `2H`; pinwheel at
fraction `f`) -/
def goldberg7XXVIII (H : ℝ) : Set Space := pin6H f 0 H

end

section
variable (f : ℝ) (g : ℝ)
/-- **Goldberg's 7-XXVIII-1**: 7-XXVIII with the quadrilateral prism of length `g` added under its base -/
def goldberg7XXVIII1 (H : ℝ) : Set Space := pin6H f g H

end

section
variable (f : ℝ) (g : ℝ)
/-- the corners of the triangular pinwheel piece of height `H` -/
def pin3HPts (H : ℝ) : Set Space :=
  {!₂[1 - 3 * f / 2, sq3 * f / 2, -H], !₂[3 * f / 2 - 1 / 2, sq3 * f / 2 - sq3 / 2, -H], !₂[0, 0, 0], !₂[1, 0, 0],
    !₂[1 - 3 * f / 2, -(sq3 * f / 2), H], !₂[1, 0, -H - g], !₂[1 - 3 * f / 2, sq3 * f / 2, -H - g],
    !₂[3 * f / 2 - 1 / 2, sq3 * f / 2 - sq3 / 2, -H - g], !₂[0, 0, -H - g]}

end

section
variable (f : ℝ) (g : ℝ)
/-- **the triangular pinwheel piece of height `H`**, with the quadrilateral prism of length `g` under its base -/
def pin3H (H : ℝ) : Set Space := convexHull ℝ (pin3HPts f g H)

end

section
variable (f : ℝ) {g : ℝ}
/-- **Goldberg's 7-XXIX**: a sixth of the equilateral triangular prism (circumradius 1, height `2H`; pinwheel at
fraction `f`) -/
def goldberg7XXIX (H : ℝ) : Set Space := pin3H f 0 H

end

section
variable (f : ℝ) (g : ℝ)
/-- **Goldberg's 7-XXIX-1**: 7-XXIX with the quadrilateral prism of length `g` added under its base -/
def goldberg7XXIX1 (H : ℝ) : Set Space := pin3H f g H

end

section
variable (a : ℝ)
/-- the corners of the screw heptahedron 7-XXX -/
def xxxPts : Set Space :=
  {!₂[1/3, 0, a/3], !₂[1/6, sq3/6, 2*a/3], !₂[2/3, 0, 2*a/3], !₂[1/3, sq3/3, 4*a/3],
    !₂[5/6, sq3/6, 4*a/3], !₂[2/3, 0, 5*a/3], !₂[2/3, sq3/3, 5*a/3], !₂[1/3, 0, 7*a/3],
    !₂[1/3, sq3/3, 7*a/3], !₂[1/6, sq3/6, 8*a/3]}

end

section
variable (a : ℝ)
/-- **the screw heptahedron 7-XXX** -/
def xxx : Set Space := convexHull ℝ (xxxPts a)

end

section
variable (a : ℝ)
/-- **Goldberg's 7-XXX**: a third of the inclined prism of regular hexagonal section (screw rise `a` per third) -/
def goldberg7XXX : Set Space := xxx a

end

section
variable (a : ℝ)
/-- the corners of the half screw heptahedron 7-XXXI -/
def xxxiPts : Set Space :=
  {!₂[1/3, 0, a/3], !₂[1/6, sq3/6, 2*a/3], !₂[2/3, 0, 2*a/3], !₂[2/3, 0, 7*a/6],
    !₂[1/3, 0, 4*a/3], !₂[1/3, sq3/3, 4*a/3], !₂[5/6, sq3/6, 4*a/3], !₂[1/6, sq3/6, 5*a/3],
    !₂[2/3, sq3/3, 5*a/3], !₂[1/3, sq3/3, 11*a/6]}

end

section
variable (a : ℝ)
/-- **the half screw heptahedron 7-XXXI** -/
def xxxi : Set Space := convexHull ℝ (xxxiPts a)

end

section
variable (a : ℝ)
/-- **Goldberg's 7-XXXI**: half of 7-XXX -/
def goldberg7XXXI : Set Space := xxxi a

end

section
/-- **Goldberg's 7-XXXII**: the half pencil cube stretched by `lam` along `x = y = z` -/
def goldberg7XXXII (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1 + (lam - 1) / 3 * (-1 + -1 + -1), -1 + (lam - 1) / 3 * (-1 + -1 + -1), -1 + (lam - 1) / 3 * (-1 + -1 + -1)], !₂[-1 + (lam - 1) / 3 * (-1 + -1 + 1), -1 + (lam - 1) / 3 * (-1 + -1 + 1), 1 + (lam - 1) / 3 * (-1 + -1 + 1)], !₂[-1 + (lam - 1) / 3 * (-1 + 1 + -1), 1 + (lam - 1) / 3 * (-1 + 1 + -1), -1 + (lam - 1) / 3 * (-1 + 1 + -1)], !₂[-1 + (lam - 1) / 3 * (-1 + 1 + 1), 1 + (lam - 1) / 3 * (-1 + 1 + 1), 1 + (lam - 1) / 3 * (-1 + 1 + 1)], !₂[1 + (lam - 1) / 3 * (1 + -1 + -1), -1 + (lam - 1) / 3 * (1 + -1 + -1), -1 + (lam - 1) / 3 * (1 + -1 + -1)], !₂[1 + (lam - 1) / 3 * (1 + -1 + 1), -1 + (lam - 1) / 3 * (1 + -1 + 1), 1 + (lam - 1) / 3 * (1 + -1 + 1)], !₂[0 + (lam - 1) / 3 * (0 + 0 + -2), 0 + (lam - 1) / 3 * (0 + 0 + -2), -2 + (lam - 1) / 3 * (0 + 0 + -2)], !₂[0 + (lam - 1) / 3 * (0 + 0 + 2), 0 + (lam - 1) / 3 * (0 + 0 + 2), 2 + (lam - 1) / 3 * (0 + 0 + 2)]}

end

section
/-- **the half pencil cube** (the member `lam = 1` of 7-XXXII) -/
def halfPencil : Set Space :=
  convexHull ℝ {!₂[-1, -1, -1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[-1, 1, 1], !₂[1, -1, -1], !₂[1, -1, 1], !₂[0, 0, -2], !₂[0, 0, 2]}

end

section
/-- **Goldberg's 7-XXXIII**: the half pencil cube cut by the plane through the axis `(1, 1, 0)` with normal
`(1, -1, t)` -/
def goldberg7XXXIII (t : ℝ) : Set Space := halfPencil ∩ {z | inner ℝ (!₂[1, -1, t] : Space) z ≤ 0}

end

section
/-- the corners of the capped square prism with `L = 1` -/
def capPrism1Pts : Set Space :=
  {!₂[-1, -1, 0], !₂[-1, -1, 1], !₂[-1, 1, 0], !₂[-1, 1, 1], !₂[1, -1, 0], !₂[1, -1, 1], !₂[1, 1, 0], !₂[0, 0, 2], !₂[1, 1, 1]}

end

section
/-- **the capped square prism**, `L = 1` -/
def capPrism1 : Set Space := convexHull ℝ capPrism1Pts

end

section
/-- the wedge between the directions `(1, t)` and `(-t, 1)` -/
def wedge34 (t : ℝ) : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[-t, 1, 0] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, t, 0] : Space) z}

end

section
/-- **Goldberg's 7-XXXIV**: the capped prism (`L = 1`) in the wedge between `(1, t)` and `(-t, 1)` -/
def goldberg7XXXIV (t : ℝ) : Set Space := capPrism1 ∩ wedge34 t

end

section
/-- the corners of the capped square prism with `L = 2` -/
def capPrism2Pts : Set Space :=
  {!₂[-1, -1, 0], !₂[-1, -1, 2], !₂[-1, 1, 0], !₂[-1, 1, 2], !₂[1, -1, 0], !₂[1, -1, 2], !₂[1, 1, 0], !₂[0, 0, 3], !₂[1, 1, 2]}

end

section
/-- **the capped square prism**, `L = 2` -/
def capPrism2 : Set Space := convexHull ℝ capPrism2Pts

end

section
/-- **Goldberg's 7-XXXIV-1**: the capped prism (`L = 2`) in the wedge between `(1, t)` and `(-t, 1)` -/
def goldberg7XXXIV1 (t : ℝ) : Set Space := capPrism2 ∩ wedge34 t

end

section
/-- the corners of the capped square prism with `L = 4` -/
def capPrism4Pts : Set Space :=
  {!₂[-1, -1, 0], !₂[-1, -1, 4], !₂[-1, 1, 0], !₂[-1, 1, 4], !₂[1, -1, 0], !₂[1, -1, 4], !₂[1, 1, 0], !₂[0, 0, 5], !₂[1, 1, 4]}

end

section
/-- **the capped square prism**, `L = 4` -/
def capPrism4 : Set Space := convexHull ℝ capPrism4Pts

end

section
/-- **Goldberg's 7-XXXIV-2**: the capped prism (`L = 4`) in the wedge between `(1, t)` and `(-t, 1)` -/
def goldberg7XXXIV2 (t : ℝ) : Set Space := capPrism4 ∩ wedge34 t

end

section
/-- **Goldberg's 7-XXXV**: the part `x ≥ 0`, `y ≤ z` of the pencil cube (its corners) -/
def goldberg7XXXV : Set Space :=
  convexHull ℝ {!₂[1, -1, -1], !₂[0, -1, -1], !₂[1, -1, 1], !₂[0, -1, 1], !₂[1, 1, 1], !₂[0, 1, 1], !₂[0, 0, 2]}

end

-- END DEFINITIONS

end Heptahedra

end GoldbergRevisited
