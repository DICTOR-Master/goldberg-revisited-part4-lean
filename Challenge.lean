module
public import Mathlib
@[expose] public section
/-!
# Goldberg Revisited, Part IV: Goldberg's space-filling octahedra fill space (statements)

**What "fills space" means here** (as in Parts I to III). `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of
isometries of Euclidean 3-space) says: `P` is a convex body (compact, convex, with non-empty interior); the index type
is countable; the copies `g i '' P` cover space; they have pairwise disjoint interiors; and they are locally finite.
`FillsSpace P` says that some such family exists.

**The pieces.** M. Goldberg, "On the space-filling octahedra", Geom. Dedicata 10 (1981) 323–335, the table of the known
convex space-filling octahedra, 8-I to 8-XXXVI. Each piece is the convex hull of its corners, or the part of a parent solid
cut off by planes, rebuilt from Goldberg's constructions and from the parents he defines in his other papers (definitions in
the namespace `GoldbergRevisited.Octahedra` below). Families are stated for every member where the proof covers every member: 8-I (right and inclined prisms), 8-II (right prisms,
and inclined ones leaning along or across the glide axis), 8-III (right prisms), 8-I-1, 8-I-2, the halves 8-I-s, 8-II-s, 8-III-s through the 2-fold axis, 8-IV, 8-V, 8-VI, 8-VII, 8-IX, 8-XXIV to
8-XXVII-0, 8-XXVIII, 8-XXIX, and (the `fam` theorems, with the linear images that keep the tiling) 8-VI-0, 8-VIII, 8-IX with unequal
caps, 8-XIV, 8-XX to 8-XXIII and their -1 forms, 13-III. 8-XXX is stated for every length of the column at the one depth read from Goldberg's drawing. One member: the pieces without a free parameter, and the members kept
for the face data. 13-III, 8-III, 8-XXII, 8-XXIII and their parts are given in the triangular frame
`hexMap : (u, v, z) ↦ (u + v/2, √3/2 · v, z)`. The definitions block begins with the Part I and Part II definitions,
unchanged, because the statements use `Space`, `FillsSpace` and helpers from them.
-/
namespace GoldbergRevisited

open Set

/-- Euclidean 3-space -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `P` is a convex body: compact, convex, with non-empty interior -/
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty

/-- **the isometric copies `g i '' P` tile space**: (d) `P` is a convex body (compact, convex, non-empty
interior), the index type is countable, and the copies (a) cover space, (b) have pairwise disjoint interiors, and
(c) are locally finite: every bounded set meets only finitely many of them -/
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite

/-- **`P` fills space**: some family of isometric copies of `P` (rotations, reflections, translations) is a
tiling in the sense of `IsTiling` -/
def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g

/-- the translation of space by the integer vector `x` -/
noncomputable def intShift (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (WithLp.toLp 2 fun i => (x i : ℝ))

/-- the centre pyramid of the unit cube: the convex hull of the face `z = 0` of `[0,1]³` and the centre -/
def cubePyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-II-0 (trapezoidal pyramid) with rhombus half-diagonals `p`, `q` and slope `s` -/
def goldberg5II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 3 * (s * p)], !₂[0, q, 2 * (s * p)]}

/-- Goldberg's 5-III (rhombic pyramid): the centre pyramid on one face of the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` -/
def goldberg5III (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, r + s, 2 * s], !₂[s, r, s],
    !₂[(r + 2 * s) / 2, (r + 2 * s) / 2, (r + 2 * s) / 2]}

/-- the TRD trapezoid pyramid, in Euclidean coordinates -/
def trdTrapezoidPyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, -(√3 / 3), -(√6 / 12)], !₂[0, -(√3 / 3), √6 / 12],
    !₂[1 / 2, -(√3 / 6), -(√6 / 6)], !₂[1 / 2, -(√3 / 6), √6 / 6]}

/-- Goldberg's 5-IV (rhombic pyramid, one third of a rhombohedron): apex the 3-fold vertex `0` of the rhombohedron
with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, over the face at the opposite vertex spanned from `(s, s, r)` -/
def goldberg5IV (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r + 2 * s, r + 2 * s, r + 2 * s], !₂[r + s, 2 * s, r + s], !₂[s, s, r],
    !₂[2 * s, r + s, r + s]}

/-- Goldberg's 5-V (truncated prism): half of the regular sphenoid Sommerville No. 1 -/
def goldberg5V : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1 / 2, -1 / 2, 1 / 2]}

/-- Goldberg's 5-VI-0 (pyramid): half of 5-V, cut by the plane `x = y` through its 2-fold axis -/
def goldberg5VI0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-VII (truncated prism): half of 5-V, cut by its mirror plane `y = 0` -/
def goldberg5VII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 0, 1 / 2], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 0, 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]}

/-- Goldberg's 5-I (triangular prism) with base `0, (b₁, 0, 0), (c₁, c₂, 0)` and lateral edge `(d₁, d₂, d₃)` -/
def goldberg5I (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, d₃], !₂[b₁ + d₁, d₂, d₃],
    !₂[c₁ + d₁, c₂ + d₂, d₃]}

/-- Goldberg's 5-II-1 (truncated prism): half of the rhombic prism with half-diagonals `p`, `q` between the planes
`z = s x` and `z = 2 h₀ - s x` -/
def goldberg5II1 (p q s h₀ : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 2 * h₀ + s * p], !₂[0, q, 2 * h₀],
    !₂[p, 0, 2 * h₀ - s * p]}

/-- Goldberg's 5-VI-1 (truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis -/
def goldberg5VI1 (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[k / 2, 1 / 2, 1 / 2], !₂[-(k / 2), -1 / 2, 1 / 2]}

/-- Goldberg's 5-VIII-1 (truncated prism, a quarter of a trapezoidal prism); `c = cot θ` -/
def goldberg5VIII1 (h c W : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[W / 2 - h * c / 2, 0, 0],
    !₂[W / 2 + h * c / 2, h, 0], !₂[W / 2 - h * c / 2, 0, h]}

/-- Goldberg's 5-VIII-0 (trapezoidal pyramid): 5-VIII-1 with `W = 3 h c` -/
def goldberg5VIII0 (h c : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[h * c, 0, 0], !₂[2 * (h * c), h, 0]}

/-- Goldberg's 5-IX (trapezoidal pyramid): half of the centre pyramid of a cube -/
def goldberg5IX (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 1 - a, -1], !₂[1, a - 1, -1], !₂[0, 0, 0], !₂[-1, -1, -1], !₂[1, -1, -1]}

/-- Goldberg's 5-X (trapezoidal pyramid): half of a special 5-IV -/
def goldberg5X (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1 - t, 1 + t, 1 - t], !₂[1 + t, 1 - t, t - 1], !₂[0, 0, 0], !₂[0, 2, 0], !₂[1, 1, -1]}

/-- Goldberg's 5-XI (truncated pyramid): half of the family-1 tetrahedron -/
def goldberg5XI (a l : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[(1 - l) / 2, (1 - l) * √3 / 2, 2 * a * (1 - l)], !₂[0, 0, 3 * a / 2],
    !₂[1, 0, a], !₂[3 / 4, √3 / 4, 3 * a / 2], !₂[1 - l, 0, a + 2 * a * l]}

/-- Goldberg's 5-XII (truncated prism): the augmented family-1 tetrahedron -/
def goldberg5XII (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a + h], !₂[1, 0, a + h],
    !₂[1 / 2, √3 / 2, 2 * a + h]}

/-- Goldberg's 5-XIII-1 (truncated prism): half of 5-XII -/
def goldberg5XIII1 (a h k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2],
    !₂[1, 0, a + h - k], !₂[1 / 2, √3 / 2, 2 * a + k]}

/-- Goldberg's 5-XIII-0 (trapezoidal pyramid): 5-XIII-1 with `k = 0` -/
def goldberg5XIII0 (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2], !₂[1, 0, a + h]}

/-- Goldberg's 5-XIV-1 (truncated prism): three per 120-degree screw period of an equilateral prism -/
def goldberg5XIV1 (p q f : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q + f],
    !₂[1, 0, 2 * p + 2 * q + f], !₂[1 / 2, √3 / 2, p + q + f]}

/-- Goldberg's 5-XIV-0 (trapezoidal pyramid): 5-XIV-1 with `f = 0` -/
def goldberg5XIV0 (p q : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q], !₂[1, 0, 2 * p + 2 * q]}

/-- Goldberg's 6-I (quadrilateral prism): base `0, (b₁, 0, 0), (c₁, c₂, 0), (d₁, d₂, 0)`, lateral edge `(e₁, e₂, e₃)` -/
def goldberg6I (b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, 0], !₂[e₁, e₂, e₃], !₂[b₁ + e₁, e₂, e₃],
    !₂[c₁ + e₁, c₂ + e₂, e₃], !₂[d₁ + e₁, d₂ + e₂, e₃]}

/-- Goldberg's 6-II-0 (truncated rhombic prism, 11 edges): rhombus half-diagonals `p`, `q`, slope `s` -/
def goldberg6II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, 3 * (s * p)],
    !₂[0, q, 2 * (s * p)], !₂[0, -q, 2 * (s * p)]}

/-- Goldberg's 6-II-1 (truncated rhombic prism, 12 edges): rhombus half-diagonals `p`, `q`, slope `s`, height `h` -/
def goldberg6II1 (p q s h : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, h + s * p],
    !₂[0, q, h], !₂[p, 0, h - s * p], !₂[0, -q, h]}

/-- Goldberg's 6-III-1 (truncated prism, 12 edges): half of the isosceles trapezoidal prism with half-widths `x₀`
(at `z = 0`) and `X` (at `z = H`) and depth `2 m`, cut by the plane `x = k y` -/
def goldberg6III1 (X x₀ H m k : ℝ) : Set Space :=
  convexHull ℝ {!₂[k * m, m, 0], !₂[-(k * m), -m, 0], !₂[-(k * m), -m, H], !₂[k * m, m, H], !₂[x₀, m, 0],
    !₂[x₀, -m, 0], !₂[X, -m, H], !₂[X, m, H]}

/-- Goldberg's 6-III-0 (truncated prism, 11 edges): 6-III-1 with `k = x₀ / m`, the cutting plane through the diagonal of
the narrow face `z = 0` -/
def goldberg6III0 (X x₀ H m : ℝ) : Set Space :=
  convexHull ℝ {!₂[x₀, m, 0], !₂[-x₀, -m, 0], !₂[-x₀, -m, H], !₂[x₀, m, H], !₂[x₀, -m, 0], !₂[X, -m, H],
    !₂[X, m, H]}

/-- Goldberg's 6-IV-1 (truncated square prism, 12 edges): one twist segment -/
def goldberg6IV1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, α - β + t],
    !₂[-1, 1, α + β + t], !₂[-1, -1, -α + β + t], !₂[1, -1, -α - β + t]}

/-- Goldberg's 6-IV-0 (truncated square prism, 11 edges): one twist segment with `t = 2 α` -/
def goldberg6IV0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, 3 * α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, α + β]}

/-- Goldberg's 6-V-1 (truncated square prism, 12 edges): two twist segments -/
def goldberg6V1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[1, 1, -α - β + 2 * t], !₂[-1, 1, α - β + 2 * t], !₂[-1, -1, α + β + 2 * t], !₂[1, -1, -α + β + 2 * t]}

/-- Goldberg's 6-V-0 (truncated square prism, 11 edges): two twist segments with `t = α + β` -/
def goldberg6V0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, 3 * α + 3 * β], !₂[1, -1, α + 3 * β]}

/-- Goldberg's 6-XVIII (truncated pentagonal prism, 12 edges, 1/2 of a prism): the prism with lateral vector
`(dx, 0, L)` over the house pentagon `(w, 0)`, `(w, b)`, `(0, b + c)`, `(-w, b)`, `(-w, 0)`, halved through its 2-fold axis (the
line `x = dx / 2`, `z = L / 2`) by the plane through the wall edge `x = -w` of the bottom pentagon and the wall edge
`x = dx + w` of the top pentagon; the part containing the bottom pentagon -/
def goldberg6XVIII (w b c L dx : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-w, 0, 0], !₂[w, b, 0], !₂[dx + w, b, L], !₂[-w, b, 0],
    !₂[0, b + c, 0], !₂[dx / 2, b + c, L / 2]}

/-- Goldberg's 6-VI (double triangular pyramid, 1/4 of a cube) -/
def goldberg6VI : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-VII (ungulated quadrilateral prism, 1/6 of the rhombohedron with edge vectors `(r, s, s)`,
`(s, r, s)`, `(s, s, r)`) -/
def goldberg6VII (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r, s, s], !₂[r + s / 2, r / 2 + s, 3 * s / 2],
    !₂[r / 2 + s, r + s / 2, 3 * s / 2], !₂[r + s / 2, r / 4 + 5 * s / 4, r / 4 + 5 * s / 4],
    !₂[r / 4 + 5 * s / 4, r + s / 2, r / 4 + 5 * s / 4], !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-X (ungulated quadrilateral pyramid, 1/3 of a rhombohedron): the rhombohedron with edge vectors
`(r, s, s)`, `(s, r, s)`, `(s, s, r)` cut by three half-planes at 120 degrees about its 3-fold axis, the first through
the direction `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6X (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r + s, r + s, 2 * s],
    !₂[(a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2), 3 * s * (a + 1) / (a + 2)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[3 * s * (a + 1) / (a + 2), (a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2)]}

/-- Goldberg's 6-VIII (ungulated quadrilateral pyramid, 1/6 of a rhombohedron): the half of the rhombohedron with edge
vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at its 3-fold vertex `0` cut by three half-planes about the axis, the
first through `d = (1, a, -1 - a)` (coefficients in the parent's edge basis `(r, s, s)`, `(s, r, s)`, `(s, s, r)`; in ambient coordinates the half-plane
runs along `(r - s) (1, a, -1 - a)`) -/
def goldberg6VIII (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r / 2 + s, r + s / 2, 3 * s / 2],
    !₂[(a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1), 3 * s / 2],
    !₂[3 * s / 2, r + s / 2, r / 2 + s],
    !₂[3 * s / 2, (a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1)],
    !₂[r / 2 + s, r / 2 + s, r / 2 + s]}

/-- Goldberg's 6-IX (double triangular pyramid, 1/12 of a cube) -/
def goldberg6IX : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 0]}

/-- Goldberg's 6-XI (double triangular pyramid, 1/4 of the space-filling octahedron): the double pyramid over the
square `[-1, 1]²` with apexes `(0, 0, ±1)` cut by the two perpendicular planes through its axis with directions
`(1, m)` and `(-m, 1)` -/
def goldberg6XI (m : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, 0], !₂[1, m, 0], !₂[0, 0, 1], !₂[0, 0, -1], !₂[-m, 1, 0]}

/-- Goldberg's 6-XII (truncated quadrilateral pyramid, 1/24 of a truncated octahedron) -/
def goldberg6XII : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 2], !₂[0, 0, 2], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[1 / 2, 1 / 2, 2],
    !₂[-1 / 2, 1 / 2, 2], !₂[0, 3 / 2, 3 / 2]}

/-- Goldberg's 6-XIII (ungulated quadrilateral pyramid, 1/12 of the 16-faced space-filler) -/
def goldberg6XIII : Set Space :=
  convexHull ℝ {!₂[1 / 2, 3 / 2, -1 / 2], !₂[-1 / 2, 3 / 2, 1 / 2], !₂[1, 1, -1 / 2], !₂[-1 / 2, 1, 1],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[0, 0, 0]}

/-- Goldberg's 6-XIV (ungulated quadrilateral pyramid, 11 edges, 1/12 of the 16-faced space-filler): the seven-faced
part over one hexagon cut by half-planes from `d = (-1, 1 + a, -a)` not cutting the small triangles (`d` in the
edge basis of the parent rhombohedron `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)`, before the swap of `y` and `z`; in the
coordinates below the first half-plane passes through the corner `(3/2, a + 1/2, -a - 1/2)`) -/
def goldberg6XIV (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[3 / 2, 1 / 2, -1 / 2], !₂[3 / 2, a + 1 / 2, -a - 1 / 2], !₂[1 / 2, 3 / 2, -1 / 2],
    !₂[-a - 1 / 2, 3 / 2, a + 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[0, 0, 0]}

/-- Goldberg's 6-XV (doubly truncated prism, 1/2 of 5-XII): 5-XII cut through its axis Y-Y by the plane meeting the
line of `CF` at height `ζ` (`A = (0, 0, 0)`, `B = (1, 0, a)`, `C = (1/2, √3/2, 2a)` the lower corners of `goldberg5XII a h`
and `D, E, F` the corners above them; Y-Y the 2-fold axis through the midpoint of `AD`; the part containing `A`, `C`, `F`); each corner `(u, v, z)` of the equilateral-prism frame is written as
`(u + v/2, √3/2 · v, z)` -/
def goldberg6XV (a h ζ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, (3 * a + h) / 2], !₂[1 / 2, √3 / 2, 2 * a], !₂[1 / 2, √3 / 2, 2 * a + h],
    !₂[(3 * a + h) / (2 * ζ - a - h) / 2, √3 / 2 * ((3 * a + h) / (2 * ζ - a - h)),
      (3 * a + h) / (2 * ζ - a - h) * (2 * ζ - 2 * a - h)],
    !₂[(3 * a + h) / (2 * ζ - a - h), 0, a * ((3 * a + h) / (2 * ζ - a - h))],
    !₂[(2 * a - ζ) / (4 * a + h - 2 * ζ) + (2 * a + h - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a + h - ζ) / (4 * a + h - 2 * ζ)), a * (6 * a + 2 * h - 3 * ζ) / (4 * a + h - 2 * ζ)],
    !₂[(2 * a + h - ζ) / (4 * a + h - 2 * ζ) + (2 * a - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a - ζ) / (4 * a + h - 2 * ζ)),
      (a * (3 * a + h - ζ) + (a + h) * (3 * a + h - 2 * ζ)) / (4 * a + h - 2 * ζ)]}

/-- Goldberg's 6-XVI (double triangular pyramid, the clam) -/
def goldberg6XVI : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, 0, 1 / 2], !₂[0, 1 / 2, 0]}

/-- Goldberg's 6-XVII (ungulated quadrilateral pyramid, 1/2 of the clam): the clam cut through its axis by the plane
with normal `(1, t, -t)` -/
def goldberg6XVII (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, 0], !₂[0, 0, 0], !₂[t / (t + 2), 0, 1 / (t + 2)], !₂[0, 1 / 2, 0],
    !₂[-t / (t + 2), 1 / (t + 2), 0], !₂[0, 1, 1]}

/-- Goldberg's 6-XIX (ungulated triangular prism, 1/2 of a prism): the prism with lateral vector `(dx, 0, L)` over the
isosceles triangle `(±w, 0)`, `(0, c)`, cut through its axis by the plane meeting the ends at `x = -e` and `x = dx + e` -/
def goldberg6XIX (w c L dx e : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-e, 0, 0], !₂[dx + e, 0, L], !₂[0, c, 0], !₂[dx / 2, c, L / 2],
    !₂[dx + e, c * (w - e) / w, L], !₂[-e, c * (w - e) / w, 0]}

/-- Goldberg's 6-XX (double triangular pyramid, 1/2 of the diamond-seven) -/
def goldberg6XX : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, 1, 1], !₂[0, 1 / 2, 0]}

/-- 6-XX-0, **our reconstruction** (no construction in Goldberg's text): 6-XX scaled by `lam` along `y` (`lam = 1` is
6-XX) -/
def goldberg6XX0 (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, lam, 1], !₂[0, lam / 2, 0]}

/-- Goldberg's 6-XXI (1980; frustum of a rhombic pyramid): one third of the seven-cube cluster, scaled by `lam`
along `x = y = z` -/
def goldberg6XXI (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3, 2 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 4 / 3],
    !₂[2 * lam / 3 - 2 / 3, 2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3], !₂[lam, lam, lam],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3, 4 * lam / 3 - 1 / 3],
    !₂[5 * lam / 3 + 1 / 3, 5 * lam / 3 + 1 / 3, 5 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 - 1 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3]}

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

/-- the regular hexagonal prism of inradius `1/2` and height `2h` (two corners on the y-axis, the sides `x = ±1/2` across the x-axis, as in 8-XXVII-0) -/
def hexT (h : ℝ) : Set Space :=
  (fun z : Space => !₂[-(Real.sqrt 3 / 3) * z 1, Real.sqrt 3 / 3 * z 0, z 2]) ''
    ({z | 0 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3 / 2} ∩ {z | 0 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3 / 2} ∩
      {z | Real.sqrt 3 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩ {z | -Real.sqrt 3 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩
      {z | -Real.sqrt 3 * z 0 + 1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩ {z | Real.sqrt 3 * z 0 + -1 * z 1 + 0 * z 2 ≤ Real.sqrt 3} ∩
      {z | 0 * z 0 + 0 * z 1 + 1 * z 2 ≤ h} ∩ {z | 0 * z 0 + 0 * z 1 + -1 * z 2 ≤ h})

/-- Part III's prism over the type-2 pentagon `(0, 3/8), (-1/4, 5/8), (-9/8, 1/2), (-1, -3/8), (-1/8, -1/2)` of height `H` -/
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

/-- the mirror `x ↔ y` -/
def swapXY : Space → Space := fun z => !₂[z 1, z 0, z 2]

/-- 8-VI-0 for every member: the two-strip piece with ridge offsets `p`, `q` and lower depth `s` -/
def fusedFam (p q s : ℝ) : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0], !₂[p, 0, 1], !₂[p, 1, 1], !₂[0, q, ((-1) * s)], !₂[1, q, ((-1) * s)]}

/-- 8-VI for every member, in coordinates of the lattice of the cell: the unit cube with a gable of ridge height `e1` on top (ridge along the second axis) and a gable of ridge height `e2` below (ridge along the first axis) -/
def gableFam (e1 e2 : ℝ) : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0], !₂[0, 0, 1], !₂[1, 0, 1], !₂[0, 1, 1], !₂[1, 1, 1], !₂[1 / 2, 0, 1 + e1], !₂[1 / 2, 1, 1 + e1], !₂[0, 1 / 2, -e2], !₂[1, 1 / 2, -e2]}

/-- the double bee-cell with cap ratio `r` in the triangular frame (`hexMap` places it in space) -/
def beeFam (r : ℝ) : Set Space := convexHull ℝ {!₂[0, 0, 1], !₂[0, 0, (-1)], !₂[1, 0, r], !₂[1, 0, ((-1) * r)], !₂[(-1), 1, r], !₂[(-1), 1, ((-1) * r)], !₂[0, (-1), r], !₂[0, (-1), ((-1) * r)], !₂[0, 1, ((1/2) + (1/2) * r)], !₂[0, 1, ((-1/2) + (-1/2) * r)], !₂[(-1), 0, ((1/2) + (1/2) * r)], !₂[(-1), 0, ((-1/2) + (-1/2) * r)], !₂[1, (-1), ((1/2) + (1/2) * r)], !₂[1, (-1), ((-1/2) + (-1/2) * r)]}

def beeHalf : Set Space := {z | 0 ≤ inner ℝ (!₂[0, (-1), 0] : Space) z}

/-- 12-II over `[-1, 1]²` with bottom slopes `p1`, `q1` and top slopes `p2`, `q2` (vertical edges of length 1) -/
def cell12aFam (p1 q1 p2 q2 : ℝ) : Set Space := convexHull ℝ {!₂[(-1), (-1), 1], !₂[(-1), (-1), 0], !₂[(-1), 0, (1 + q2)], !₂[(-1), 0, ((-1) * q1)], !₂[(-1), 1, 1], !₂[(-1), 1, 0], !₂[0, (-1), (1 + p2)], !₂[0, (-1), ((-1) * p1)], !₂[0, 0, (1 + q2 + p2)], !₂[0, 0, ((-1) * q1 + (-1) * p1)], !₂[0, 1, (1 + p2)], !₂[0, 1, ((-1) * p1)], !₂[1, (-1), 1], !₂[1, (-1), 0], !₂[1, 0, (1 + q2)], !₂[1, 0, ((-1) * q1)], !₂[1, 1, 1], !₂[1, 1, 0]}

/-- 12-V over the trapezoid `(±c, 1), (±(2 - c), -1)`, top and bottom of slope 1, vertical edges of length `L` -/
def trap12VFam (c L : ℝ) : Set Space := convexHull ℝ {!₂[c, 1, ((1/2) * L)], !₂[c, 1, ((-1/2) * L)], !₂[((-1) * c), 1, ((1/2) * L)], !₂[((-1) * c), 1, ((-1/2) * L)], !₂[(2 + (-1) * c), (-1), ((1/2) * L)], !₂[(2 + (-1) * c), (-1), ((-1/2) * L)], !₂[((-2) + c), (-1), ((1/2) * L)], !₂[((-2) + c), (-1), ((-1/2) * L)], !₂[0, 1, ((1/2) * L + c * c)], !₂[0, 1, ((-1/2) * L + (-1) * c * c)], !₂[0, (-1), (4 + (1/2) * L + (-4) * c + c * c)], !₂[0, (-1), ((-4) + (-1/2) * L + 4 * c + (-1) * c * c)], !₂[1, 0, (2 + (1/2) * L + (-2) * c + c * c)], !₂[1, 0, ((-2) + (-1/2) * L + 2 * c + (-1) * c * c)], !₂[(-1), 0, (2 + (1/2) * L + (-2) * c + c * c)], !₂[(-1), 0, ((-2) + (-1/2) * L + 2 * c + (-1) * c * c)], !₂[0, ((-1) + c), (4 + (1/2) * L + (-4) * c + 2 * c * c)], !₂[0, ((-1) + c), ((-4) + (-1/2) * L + 4 * c + (-2) * c * c)]}

/-- 8-XXI: Part III's 7-XXVII piece (pinwheel parameter `f`, height `2 H1`) joined to the mirrored piece of height `2 H2` -/
def join21Fam (f H1 H2 : ℝ) : Set Space := convexHull ℝ {!₂[(1 + (-1) * f), ((-1) * f), 0], !₂[f, (1 + (-1) * f), 0], !₂[0, 0, ((-1) * H1)], !₂[1, 0, ((-1) * H1)], !₂[(1 + (-1) * f), f, ((-2) * H1)], !₂[0, 0, H2], !₂[1, 0, H2], !₂[(1 + (-1) * f), f, (2 * H2)]}

/-- 8-XXI-1: the same with a prism of height `d` over the quad between -/
def join21iFam (f H1 H2 d : ℝ) : Set Space := convexHull ℝ {!₂[(1 + (-1) * f), ((-1) * f), 0], !₂[f, (1 + (-1) * f), 0], !₂[0, 0, ((-1) * H1)], !₂[1, 0, ((-1) * H1)], !₂[(1 + (-1) * f), f, ((-2) * H1)], !₂[(1 + (-1) * f), ((-1) * f), d], !₂[f, (1 + (-1) * f), d], !₂[0, 0, (d + H2)], !₂[1, 0, (d + H2)], !₂[(1 + (-1) * f), f, (d + 2 * H2)]}

/-- 13-III with layer height `h` in the triangular frame (`hexMap` places it in space) -/
def cell13Fam (h : ℝ) : Set Space := convexHull ℝ {!₂[(-1), 1, (1/2)], !₂[(-1), 1, ((-1/2) + h)], !₂[(-2/3), (1/3), 0], !₂[(-2/3), (1/3), h], !₂[(-1/3), (-1/3), 0], !₂[(-1/3), (-1/3), h], !₂[(-1/3), (2/3), 0], !₂[(-1/3), (2/3), h], !₂[0, (-1), (1/2)], !₂[0, (-1), ((-1/2) + h)], !₂[0, 0, ((1/2) + h)], !₂[(1/3), (-2/3), 0], !₂[(1/3), (-2/3), h], !₂[(1/3), (1/3), 0], !₂[(1/3), (1/3), h], !₂[(2/3), (-1/3), 0], !₂[(2/3), (-1/3), h], !₂[1, 0, (1/2)], !₂[1, 0, ((-1/2) + h)]}

/-- 8-I for every member, in coordinates of the lattice of the prism: the prism of height 1 over the unit square with a triangle of height `e1` and apex `(p, 1 + e1)` on its upper side and a triangle of height `e2` and apex `(q, -e2)` on its lower side (a hexagon with two opposite sides parallel and equal) -/
def hexGableFam (p q e1 e2 : ℝ) : Set Space := convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0], !₂[p, 1 + e1, 0], !₂[q, -e2, 0], !₂[0, 0, 1], !₂[1, 0, 1], !₂[0, 1, 1], !₂[1, 1, 1], !₂[p, 1 + e1, 1], !₂[q, -e2, 1]}

/-- strictly convex position of six points of the plane, counter-clockwise: each point lies strictly to the left of every side it is not on -/
def ConvexPos6 (V : Fin 6 → ℝ × ℝ) : Prop := ∀ i j : Fin 6, j ≠ i → j ≠ i + 1 → 0 < (V (i + 1) - V i).1 * (V j - V i).2 - (V (i + 1) - V i).2 * (V j - V i).1

/-- the right prism of height `H` over the hexagon with corners `V 0, …, V 5` -/
def hexPrism (V : Fin 6 → ℝ × ℝ) (H : ℝ) : Set Space := convexHull ℝ ((fun p : ℝ × ℝ => !₂[p.1, p.2, 0]) '' {V 0, V 1, V 2, V 3, V 4, V 5} ∪ (fun p : ℝ × ℝ => !₂[p.1, p.2, H]) '' {V 0, V 1, V 2, V 3, V 4, V 5})

/-- the hexagons of the second family (`B + C + E = 2π`, `AB = DE`, `CD = EF`) in normal form: the glide reflection `(x, y) ↦ (x + p, -y)` takes `A, B` to `D, E`, the half-turns about `(0, q/2)` and `(0, -q/2)` exchange `A, F` and `B, C` -/
def hex2Pts (a1 a2 b1 b2 p q : ℝ) : Fin 6 → ℝ × ℝ := ![(a1, a2), (b1, b2), (-b1, -q - b2), (a1 + p, -a2), (b1 + p, -b2), (-a1, q - a2)]

/-- the hexagons of the third family (`B = D = F = 2π/3`, `AB = BC`, `CD = DE`, `EF = FA`) in the triangular frame, `B, D, F = (0, 0), (1, 0), (0, 1)`: `C`, `E` are the images of `A` under the turns by a third about `B` and `F` -/
def hex3Pts (a1 a2 : ℝ) : Fin 6 → ℝ × ℝ := ![(a1, a2), (0, 0), (a2, -a1 - a2), (1, 0), (1 - a1 - a2, a1 + 1), (0, 1)]

/-- the reflection of the plane in the line through `(x0, y0)` with unit direction `(cx, sx)` -/
def lineRefl (cx sx x0 y0 : ℝ) (P : ℝ × ℝ) : ℝ × ℝ := (x0 + (cx ^ 2 - sx ^ 2) * (P.1 - x0) + 2 * cx * sx * (P.2 - y0), y0 + 2 * cx * sx * (P.1 - x0) - (cx ^ 2 - sx ^ 2) * (P.2 - y0))

/-- 8-XXII: Part III's 7-XXVIII piece (pinwheel parameter `f`, height `2 H1`) joined to the mirrored piece of height `2 H2`, in the triangular frame -/
def join22Fam (f H1 H2 : ℝ) : Set Space := convexHull ℝ {!₂[1, ((-1) * f), 0], !₂[f, (1 + (-1) * f), 0], !₂[0, 0, ((-1) * H1)], !₂[1, 0, ((-1) * H1)], !₂[(1 + (-1) * f), f, ((-2) * H1)], !₂[0, 0, H2], !₂[1, 0, H2], !₂[(1 + (-1) * f), f, (2 * H2)]}

/-- 8-XXII-1: the same with a prism of height `d` over the quadrilateral between -/
def join22iFam (f H1 H2 d : ℝ) : Set Space := convexHull ℝ {!₂[1, ((-1) * f), 0], !₂[f, (1 + (-1) * f), 0], !₂[0, 0, ((-1) * H1)], !₂[1, 0, ((-1) * H1)], !₂[(1 + (-1) * f), f, ((-2) * H1)], !₂[1, ((-1) * f), d], !₂[f, (1 + (-1) * f), d], !₂[0, 0, (d + H2)], !₂[1, 0, (d + H2)], !₂[(1 + (-1) * f), f, (d + 2 * H2)]}

/-- 8-XXIII: Part III's 7-XXIX piece (pinwheel parameter `f`, height `2 H1`) joined to the mirrored piece of height `2 H2`, in the triangular frame -/
def join23Fam (f H1 H2 : ℝ) : Set Space := convexHull ℝ {!₂[(1 + (-1) * f), ((-1) * f), 0], !₂[((-1) + 2 * f), (1 + (-1) * f), 0], !₂[0, 0, ((-1) * H1)], !₂[1, 0, ((-1) * H1)], !₂[(1 + (-2) * f), f, ((-2) * H1)], !₂[0, 0, H2], !₂[1, 0, H2], !₂[(1 + (-2) * f), f, (2 * H2)]}

/-- 8-XXIII-1: the same with a prism of height `d` over the quadrilateral between -/
def join23iFam (f H1 H2 d : ℝ) : Set Space := convexHull ℝ {!₂[(1 + (-1) * f), ((-1) * f), 0], !₂[((-1) + 2 * f), (1 + (-1) * f), 0], !₂[0, 0, ((-1) * H1)], !₂[1, 0, ((-1) * H1)], !₂[(1 + (-2) * f), f, ((-2) * H1)], !₂[(1 + (-1) * f), ((-1) * f), d], !₂[((-1) + 2 * f), (1 + (-1) * f), d], !₂[0, 0, (d + H2)], !₂[1, 0, (d + H2)], !₂[(1 + (-2) * f), f, (d + 2 * H2)]}

/-- the shear `(x, y, z) ↦ (x + c z, y + d z, z)` -/
def shearMap (c d : ℝ) : Space → Space := fun z => !₂[z 0 + c * z 2, z 1 + d * z 2, z 2]

/-- **8-I (one member, for the face data; every member: `hexGableFam`): the right prism over a hexagon of the first family, not centrally symmetric** -/
def goldberg8I : Set Space := p8IPrism

/-- **8-II (one member, for the face data; every member: `hexPrism (hex2Pts ..)`): the right prism over a hexagon of the second family only** -/
def goldberg8II : Set Space := p8IIPrism

/-- **8-III (one member, for the face data; every member: `hexPrism (hex3Pts ..)`): the right prism over a symmetric hexagon of the third family** -/
def goldberg8III : Set Space := hexMap '' p8IIIPrism

/-- **8-I-1 (one member): the segment of the column over the regular hexagon between planes P_0 and P_1 of Goldberg's Fig. 1** -/
def goldberg8I1 : Set Space := hexMap '' p8I1Prism

/-- **8-I-2 (one member): the segment between P_0 and P_2** -/
def goldberg8I2 : Set Space := hexMap '' p8I2Prism

/-- **8-I-1 for every rise 2c and tilt ct: the column over the regular hexagon of unit circumradius between z = c t u_0 . (x, y) and z = 2 c + c t u_1 . (x, y), u_k turning by 60 degrees** -/
def goldberg8I1fam (c t : ℝ) : Set Space := convexHull ℝ {!₂[1, 0, c * t], !₂[(1/2), √3 / 2, c * ((1/2) * t)], !₂[(-1/2), √3 / 2, c * ((-1/2) * t)], !₂[(-1), 0, c * ((-1) * t)], !₂[(-1/2), -(√3 / 2), c * ((-1/2) * t)], !₂[(1/2), -(√3 / 2), c * ((1/2) * t)], !₂[1, 0, c * (2 + (1/2) * t)], !₂[(1/2), √3 / 2, c * (2 + t)], !₂[(-1/2), √3 / 2, c * (2 + (1/2) * t)], !₂[(-1), 0, c * (2 + (-1/2) * t)], !₂[(-1/2), -(√3 / 2), c * (2 + (-1) * t)], !₂[(1/2), -(√3 / 2), c * (2 + (-1/2) * t)]}

/-- **8-I-2 for every rise 4c and tilt ct: the segment between z = c t u_0 . (x, y) and z = 4 c + c t u_2 . (x, y)** -/
def goldberg8I2fam (c t : ℝ) : Set Space := convexHull ℝ {!₂[1, 0, c * t], !₂[(1/2), √3 / 2, c * ((1/2) * t)], !₂[(-1/2), √3 / 2, c * ((-1/2) * t)], !₂[(-1), 0, c * ((-1) * t)], !₂[(-1/2), -(√3 / 2), c * ((-1/2) * t)], !₂[(1/2), -(√3 / 2), c * ((1/2) * t)], !₂[1, 0, c * (4 + (-1/2) * t)], !₂[(1/2), √3 / 2, c * (4 + (1/2) * t)], !₂[(-1/2), √3 / 2, c * (4 + t)], !₂[(-1), 0, c * (4 + (1/2) * t)], !₂[(-1/2), -(√3 / 2), c * (4 + (-1/2) * t)], !₂[(1/2), -(√3 / 2), c * (4 + (-1) * t)]}

/-- **8-XXII (one member, for the face data; every member: `join22Fam`): the join of two 7-XXVIII pieces of different heights** -/
def goldberg8XXII : Set Space := hexMap '' p8XXIIPrism

/-- **8-XXIII (one member, for the face data; every member: `join23Fam`): the join of two 7-XXIX pieces of different heights** -/
def goldberg8XXIII : Set Space := hexMap '' p8XXIIIPrism

/-- **8-XXII-1 (one member, for the face data; every member: `join22iFam`): 8-XXII with a prism over the quadrilateral inserted** -/
def goldberg8XXII1 : Set Space := hexMap '' p8XXIIiPrism

/-- **8-XXIII-1 (one member, for the face data; every member: `join23iFam`): 8-XXIII with a prism over the quadrilateral inserted** -/
def goldberg8XXIII1 : Set Space := hexMap '' p8XXIIIiPrism

/-- **8-II-s and 8-II-s-0: halves of a symmetric member of 8-II by planes through its 2-fold axis (every member: `goldberg8IIsfam_fillsSpace`)** -/
def goldberg8IIs (t r : ℝ) : Set Space := p8IIsPrism ∩ {z | inner ℝ (!₂[(-44/25) * t, 0 * t, r] : Space) z ≤ 0 * t}

/-- **8-I-s and 8-I-s-0: the part of a prism of 8-I on one side of a plane (the theorems take the hexagons with a line of symmetry and the planes through the 2-fold axis)** -/
def goldberg8Is (p q e1 e2 n₀ n₁ n₂ d : ℝ) : Set Space := hexGableFam p q e1 e2 ∩ {z | inner ℝ (!₂[n₀, n₁, n₂] : Space) z ≤ d}

/-- **8-III-s and 8-III-s-0: halves of 8-III by planes through its 2-fold axis** -/
def goldberg8IIIs (t r : ℝ) : Set Space := hexMap '' (p8IIIPrism ∩ {z | inner ℝ (!₂[(3/2) * t, 3 * t, r] : Space) z ≤ 3 * t})

/-- **8-IV: central halves of the prism over a centrally symmetric hexagon with a mirror line** -/
def goldberg8IV (w b c L dx n₀ n₁ n₂ d : ℝ) : Set Space := hexQ w b c L dx ∩ {z | inner ℝ (!₂[n₀, n₁, n₂] : Space) z ≤ d}

/-- **8-V: the square bipyramid stretched in the direction (1, 1, 1)** -/
def goldberg8V (lam : ℝ) : Set Space := stretch111 lam '' bipyramid

/-- **8-XXIX: central halves of 8-V** -/
def goldberg8XXIX (lam : ℝ) (n : Space) : Set Space := goldberg8V lam ∩ {z | inner ℝ n z ≤ 0}

/-- **8-VI: the gabled rhombohedron (one member, for the face data; every member: `gableFam`)** -/
def goldberg8VI : Set Space := gable

/-- **8-VI-0: the fused prisms** -/
def goldberg8VI0 : Set Space := fused

/-- **8-VII-1: halves of the capped cube through its axis** -/
def goldberg8VII1 (a b : ℝ) : Set Space := capPrism2 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VII-2: halves of the capped double cube** -/
def goldberg8VII2 (a b : ℝ) : Set Space := capPrism4 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VII-3: halves of the capped half-cube** -/
def goldberg8VII3 (a b : ℝ) : Set Space := capPrism1 ∩ {z | inner ℝ (!₂[a, b, 0] : Space) z ≤ 0}

/-- **8-VIII: half of the double bee-cell by its mirror** -/
def goldberg8VIII : Set Space := doubleBee ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-IX: half of 12-II through four edges** -/
def goldberg8IX (a b u w L : ℝ) : Set Space := cell12 a b u w L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-IX from 12-II with unequal caps** -/
def goldberg8IXa : Set Space := cell12a ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-X: a quarter of the ten-of-diamonds** -/
def goldberg8X : Set Space := todLow ∩ {z | inner ℝ (!₂[1, 1 / 2, 0] : Space) z ≤ 0}

/-- **8-XI: a quarter of the ten-of-diamonds** -/
def goldberg8XI : Set Space := todLow ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XII: a quarter of the pencil cube** -/
def goldberg8XII : Set Space := pencilHalf ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XIII: a quarter of the rhombic dodecahedron** -/
def goldberg8XIII : Set Space := cell12 (Real.sqrt 2) (Real.sqrt 2) 1 1 0 ∩ {z | inner ℝ (!₂[0, 0, -1] : Space) z ≤ 0} ∩ {z | inner ℝ (!₂[2, -1, 0] : Space) z ≤ 0}

/-- **13-III (one member)** -/
def goldberg13III : Set Space := hexMap '' cell13

/-- **8-XIV: a third of 13-III** -/
def goldberg8XIV : Set Space := hexMap '' (cell13 ∩ t13cone)

/-- **8-XV: a quarter of the square honeycomb cell** -/
def goldberg8XV : Set Space := (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[-1, -1, 2] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XVI** -/
def goldberg8XVI : Set Space := (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[1, 1, 1] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[1, -1, 0] : Space) z ≤ 0}

/-- **8-XVII** -/
def goldberg8XVII : Set Space := (cell12 1 1 (1 / 2) (1 / 2) (1 / 2) ∩ {z | inner ℝ (!₂[3, 0, -4] : Space) z ≤ 0}) ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XVIII: a sixth of the truncated octahedron** -/
def goldberg8XVIII : Set Space := truncOct ∩ p4XVIIIcone

/-- **8-XIX** -/
def goldberg8XIX : Set Space := truncOct ∩ p4XIXcone

/-- **8-XX: half of 12-V by its mirror** -/
def goldberg8XX : Set Space := trap12V ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}

/-- **8-XXI (one member)** -/
def goldberg8XXI : Set Space := join21

/-- **8-XXI-1 (one member)** -/
def goldberg8XXI1 : Set Space := join21i

/-- **8-XXIV: slices of 7-XXVII** -/
def goldberg8XXIV (f H h : ℝ) : Set Space := pinH f H ∩ zslab h

/-- **8-XXV: slices of 7-XXVIII** -/
def goldberg8XXV (f H h : ℝ) : Set Space := pin6H f H ∩ zslab h

/-- **8-XXVI: slices of 7-XXIX** -/
def goldberg8XXVI (f H h : ℝ) : Set Space := pin3H f H ∩ zslab h

/-- **8-XXVII** -/
def goldberg8XXVII : Set Space := truncOct ∩ p4XXVIIcone

/-- **8-XXVII-0: hexagonal cuts of 7-XXIX** -/
def goldberg8XXVII0 (f H h : ℝ) : Set Space := pin3H f H ∩ hexT h

/-- **8-XXVII as Goldberg's figure draws it: the sixth of the hexagonal prism**: Part III's 7-XXIX of height `H` cut by the
regular hexagonal prism of inradius `1/2` and the same height (the member `h = H` of 8-XXVII-0) -/
def goldberg8XXVIIhex (f H : ℝ) : Set Space := pin3H f H ∩ hexT H

/-- **8-XXVIII: halves of the symmetric pentagonal prism through its 2-fold axis** -/
def goldberg8XXVIII (H k : ℝ) : Set Space := pent7II H ∩ {z | inner ℝ (!₂[k, -k, 1] : Space) z ≤ H / 2 - 5 / 8 * k}

/-- **8-XXX (Goldberg: a quarter of the regular hexagonal prism)**, rebuilt from Goldberg's drawing: hexagon of
side 1 with a vertex up, axis `x`, the member `z₉ = -3/4` read from the drawing, length `L` of the column -/
def goldberg8XXX (L : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, -1], !₂[L, 0, -1], !₂[0, 0, -3 / 4], !₂[L, 0, -3 / 4], !₂[0, √3 / 4, -3 / 4],
    !₂[L, √3 / 4, -3 / 4], !₂[L / 12, √3 / 2, -1 / 2], !₂[11 * L / 12, √3 / 2, -1 / 2], !₂[5 * L / 12, √3 / 2, 1 / 2],
    !₂[7 * L / 12, √3 / 2, 1 / 2], !₂[L / 2, 0, 3 / 4], !₂[L / 2, √3 / 4, 3 / 4]}

/-- **8-XXXI** -/
def goldberg8XXXI : Set Space := truncOct ∩ p4XXXIcone

/-- **8-XXXII: a third of the nine-faced quarter of 16-I** -/
def goldberg8XXXII : Set Space := cell16Quarter ∩ wXXXIIcone

/-- **8-XXXIII: a quarter of 16-I** -/
def goldberg8XXXIII : Set Space := cell16Half ∩ {z | inner ℝ (!₂[0, 1, -1] : Space) z ≤ 0}

/-- **8-XXXIV: a quarter of 16-I** -/
def goldberg8XXXIV : Set Space := cell16Half ∩ {z | inner ℝ (!₂[0, 1, 0] : Space) z ≤ 0}

/-- **8-XXXV: half of the pencil cube** -/
def goldberg8XXXV : Set Space := pencil ∩ {z | inner ℝ (!₂[0, 1, -1] : Space) z ≤ 0}

/-- **7-XXXVI: a third of the nine-faced quarter of 16-I** -/
def goldberg7XXXVI : Set Space := cell16Quarter ∩ wXXXVIcone

end Octahedra

-- END DEFINITIONS

namespace Octahedra

open Set

theorem goldberg8I_fillsSpace : FillsSpace goldberg8I := by sorry

theorem goldberg8II_fillsSpace : FillsSpace goldberg8II := by sorry

theorem goldberg8III_fillsSpace : FillsSpace goldberg8III := by sorry

theorem goldberg8I1_fillsSpace : FillsSpace goldberg8I1 := by sorry

theorem goldberg8I2_fillsSpace : FillsSpace goldberg8I2 := by sorry

theorem goldberg8I1fam_fillsSpace (c t : ℝ) (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t < 2) : FillsSpace (goldberg8I1fam c t) := by sorry

theorem goldberg8I2fam_fillsSpace (c t : ℝ) (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t < 8 / 3) : FillsSpace (goldberg8I2fam c t) := by sorry

theorem goldberg8XXII_fillsSpace : FillsSpace goldberg8XXII := by sorry

theorem goldberg8XXIII_fillsSpace : FillsSpace goldberg8XXIII := by sorry

theorem goldberg8XXII1_fillsSpace : FillsSpace goldberg8XXII1 := by sorry

theorem goldberg8XXIII1_fillsSpace : FillsSpace goldberg8XXIII1 := by sorry

theorem goldberg8IIs_fillsSpace (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) : FillsSpace (goldberg8IIs t r) := by sorry

theorem goldberg8IIIs_fillsSpace (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) : FillsSpace (goldberg8IIIs t r) := by sorry

theorem goldberg8IV_fillsSpace {w b c L dx : ℝ} (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) {n₀ n₁ n₂ d : ℝ} (hn : ¬ (n₀ = 0 ∧ n₁ = 0 ∧ n₂ = 0)) (hd : 2 * d = n₀ * dx + n₂ * L) : FillsSpace (goldberg8IV w b c L dx n₀ n₁ n₂ d) := by sorry

theorem goldberg8V_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg8V lam) := by sorry

theorem goldberg8XXIX_fillsSpace (lam : ℝ) (hl : 0 < lam) {n : Space} (hn : n ≠ 0) : FillsSpace (goldberg8XXIX lam n) := by sorry

theorem goldberg8VI0_fillsSpace : FillsSpace goldberg8VI0 := by sorry

theorem goldberg8VI0_image (A : Space ≃L[ℝ] Space) : FillsSpace (A '' goldberg8VI0) := by sorry

theorem goldberg8VII1_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) : FillsSpace (goldberg8VII1 a b) := by sorry

theorem goldberg8VII2_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) : FillsSpace (goldberg8VII2 a b) := by sorry

theorem goldberg8VII3_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) : FillsSpace (goldberg8VII3 a b) := by sorry

theorem goldberg8VIII_fillsSpace : FillsSpace goldberg8VIII := by sorry

theorem goldberg8VIII_image (A : Space ≃L[ℝ] Space) (hA : ∀ z, A (swapXY z) = swapXY (A z)) : FillsSpace (A '' goldberg8VIII) := by sorry

theorem goldberg8IX_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L) : FillsSpace (goldberg8IX a b u w L) := by sorry

theorem goldberg8IXa_fillsSpace : FillsSpace goldberg8IXa := by sorry

theorem goldberg8IXa_image {a p q r s : ℝ} (h : a * (p * s - q * r) ≠ 0) : FillsSpace (yzMap a p q r s '' goldberg8IXa) := by sorry

theorem goldberg8X_fillsSpace : FillsSpace goldberg8X := by sorry

theorem goldberg8XI_fillsSpace : FillsSpace goldberg8XI := by sorry

theorem goldberg8XII_fillsSpace : FillsSpace goldberg8XII := by sorry

theorem goldberg8XIII_fillsSpace : FillsSpace goldberg8XIII := by sorry

theorem goldberg13III_fillsSpace : FillsSpace goldberg13III := by sorry

theorem goldberg13III_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg13III) := by sorry

theorem goldberg8XIV_fillsSpace : FillsSpace goldberg8XIV := by sorry

theorem goldberg8XIV_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg8XIV) := by sorry

theorem goldberg8XV_fillsSpace : FillsSpace goldberg8XV := by sorry

theorem goldberg8XVI_fillsSpace : FillsSpace goldberg8XVI := by sorry

theorem goldberg8XVII_fillsSpace : FillsSpace goldberg8XVII := by sorry

theorem goldberg8XVIII_fillsSpace : FillsSpace goldberg8XVIII := by sorry

theorem goldberg8XIX_fillsSpace : FillsSpace goldberg8XIX := by sorry

theorem goldberg8XX_fillsSpace : FillsSpace goldberg8XX := by sorry

theorem goldberg8XX_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg8XX) := by sorry

theorem goldberg8XXI_fillsSpace : FillsSpace goldberg8XXI := by sorry

theorem goldberg8XXI_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg8XXI) := by sorry

theorem goldberg8XXI1_fillsSpace : FillsSpace goldberg8XXI1 := by sorry

theorem goldberg8XXI1_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg8XXI1) := by sorry

theorem goldberg8XXIV_fillsSpace {f H h : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) (hh : 0 < h) (hhH : h ≤ H) : FillsSpace (goldberg8XXIV f H h) := by sorry

theorem goldberg8XXV_fillsSpace {f H h : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) (hh : 0 < h) (hhH : h ≤ H) : FillsSpace (goldberg8XXV f H h) := by sorry

theorem goldberg8XXVI_fillsSpace {f H h : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) (hh : 0 < h) (hhH : h ≤ H) : FillsSpace (goldberg8XXVI f H h) := by sorry

theorem goldberg8XXVII_fillsSpace : FillsSpace goldberg8XXVII := by sorry

theorem goldberg8XXVII0_fillsSpace {f H h : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) (hh : 0 < h) (hhH : h ≤ H) : FillsSpace (goldberg8XXVII0 f H h) := by sorry

theorem goldberg8XXVIIhex_fillsSpace {f H : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) : FillsSpace (goldberg8XXVIIhex f H) := by sorry

theorem goldberg8XXVIII_fillsSpace {H : ℝ} (hH : 0 < H) (k : ℝ) : FillsSpace (goldberg8XXVIII H k) := by sorry

theorem goldberg8XXX_fillsSpace (L : ℝ) (hL : 0 < L) : FillsSpace (goldberg8XXX L) := by sorry

theorem goldberg8XXXI_fillsSpace : FillsSpace goldberg8XXXI := by sorry

theorem goldberg8XXXII_fillsSpace : FillsSpace goldberg8XXXII := by sorry

theorem goldberg8XXXIII_fillsSpace : FillsSpace goldberg8XXXIII := by sorry

theorem goldberg8XXXIV_fillsSpace : FillsSpace goldberg8XXXIV := by sorry

theorem goldberg8XXXV_fillsSpace : FillsSpace goldberg8XXXV := by sorry

theorem goldberg7XXXVI_fillsSpace : FillsSpace goldberg7XXXVI := by sorry

theorem goldberg8VIfam_image (e1 e2 : ℝ) (he1 : 0 < e1) (he2 : 0 < e2) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' gableFam e1 e2) := by sorry

theorem goldberg8VI0fam_image (p q s : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' fusedFam p q s) := by sorry

theorem goldberg8VIIIfam_fillsSpace (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : FillsSpace (hexMap '' (beeFam r ∩ beeHalf)) := by sorry

theorem goldberg8IXfam_image (p1 q1 p2 q2 : ℝ) (h1 : 0 < p1) (h2 : 0 < q1) (h3 : 0 < p2) (h4 : 0 < q2) {a p q r s : ℝ} (h : a * (p * s - q * r) ≠ 0) : FillsSpace (yzMap a p q r s '' (cell12aFam p1 q1 p2 q2 ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0})) := by sorry

theorem goldberg13IIIfam_image (h : ℝ) (hh : 1 < h) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' (hexMap '' cell13Fam h)) := by sorry

theorem goldberg8XIVfam_image (h : ℝ) (hh : 1 < h) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' (hexMap '' (cell13Fam h ∩ t13cone))) := by sorry

theorem goldberg8XXfam_image (c L : ℝ) (hc1 : 1 < c) (hc2 : c < 2) (hL : 0 < L) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (trap12VFam c L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0})) := by sorry

theorem goldberg8XXIfam_image (f H1 H2 : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' join21Fam f H1 H2) := by sorry

theorem goldberg8XXI1fam_image (f H1 H2 d : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) (hd : 0 < d) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' join21iFam f H1 H2 d) := by sorry

theorem goldberg8Ifam_image (p q e1 e2 : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (he1 : 0 < e1) (he2 : 0 < e2) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' hexGableFam p q e1 e2) := by sorry

theorem goldberg8Is_image (p e t r : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (he : 0 < e) (hn : ¬ (t = 0 ∧ r = 0)) {a b c : ℝ} (h : a * b * c ≠ 0) : FillsSpace (yzMap a b 0 0 c '' goldberg8Is p p e e 0 t r ((t + r) / 2)) := by sorry

theorem goldberg8Is_image2 (e1 e2 t r : ℝ) (he1 : 0 < e1) (he2 : 0 < e2) (hn : ¬ (t = 0 ∧ r = 0)) {a b c : ℝ} (h : a * b * c ≠ 0) : FillsSpace (yzMap a b 0 0 c '' goldberg8Is (1 / 2) (1 / 2) e1 e2 t 0 r ((t + r) / 2)) := by sorry

theorem goldberg8IIfam_fillsSpace (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : ConvexPos6 (hex2Pts a1 a2 b1 b2 p q)) : FillsSpace (hexPrism (hex2Pts a1 a2 b1 b2 p q) H) := by sorry

theorem goldberg8IIfam_imageX (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : ConvexPos6 (hex2Pts a1 a2 b1 b2 p q)) (c : ℝ) : FillsSpace (shearMap c 0 '' hexPrism (hex2Pts a1 a2 b1 b2 p q) H) := by sorry

theorem goldberg8IIfam_imageY (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : ConvexPos6 (hex2Pts a1 a2 b1 b2 p q)) (c : ℝ) : FillsSpace (shearMap 0 c '' hexPrism (hex2Pts a1 a2 b1 b2 p q) H) := by sorry

theorem goldberg8IIsfam_fillsSpace (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : ConvexPos6 (hex2Pts a1 a2 b1 b2 p q)) {cx sx : ℝ} (x0 y0 : ℝ) (hu : cx ^ 2 + sx ^ 2 = 1) (hsym : ∀ i, ∃ j, lineRefl cx sx x0 y0 (hex2Pts a1 a2 b1 b2 p q i) = hex2Pts a1 a2 b1 b2 p q j) (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) : FillsSpace (hexPrism (hex2Pts a1 a2 b1 b2 p q) H ∩ {z | inner ℝ (!₂[-sx * t, cx * t, r] : Space) z ≤ (cx * y0 - sx * x0) * t + r * H / 2}) := by sorry

theorem goldberg8IIIfam_image (a1 a2 : ℝ) (hc : ConvexPos6 (hex3Pts a1 a2)) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' hexPrism (hex3Pts a1 a2) 1)) := by sorry

theorem goldberg8IIIsfam_image (s : ℝ) (hc : ConvexPos6 (hex3Pts (1 - 2 * s) s)) (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' (hexPrism (hex3Pts (1 - 2 * s) s) 1 ∩ {z | inner ℝ (!₂[t, 2 * t, r] : Space) z ≤ t + r / 2}))) := by sorry

theorem goldberg8XXIIfam_image (f H1 H2 : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' join22Fam f H1 H2)) := by sorry

theorem goldberg8XXII1fam_image (f H1 H2 d : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) (hd : 0 < d) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' join22iFam f H1 H2 d)) := by sorry

theorem goldberg8XXIIIfam_image (f H1 H2 : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' join23Fam f H1 H2)) := by sorry

theorem goldberg8XXIII1fam_image (f H1 H2 d : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) (hd : 0 < d) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' join23iFam f H1 H2 d)) := by sorry

theorem goldberg8I_faces : FaceData goldberg8I 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by sorry

theorem goldberg8II_faces : FaceData goldberg8II 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by sorry

theorem goldberg8III_faces : FaceData goldberg8III 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by sorry

theorem goldberg8I1_faces : FaceData goldberg8I1 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by sorry

theorem goldberg8I2_faces : FaceData goldberg8I2 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by sorry

theorem goldberg8VI_faces : FaceData goldberg8VI 12 8 18 [(5, 4), (4, 4), (3, 0)] [(3, 12)] := by sorry

theorem goldberg8VI0_faces : FaceData goldberg8VI0 8 8 14 [(4, 4), (3, 4)] [(4, 4), (3, 4)] := by sorry

theorem goldberg8XXI_faces : FaceData goldberg8XXI 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)] := by sorry

theorem goldberg8XXI1_faces : FaceData goldberg8XXI1 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)] := by sorry

theorem goldberg8XXII_faces : FaceData goldberg8XXII 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)] := by sorry

theorem goldberg8XXIII_faces : FaceData goldberg8XXIII 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)] := by sorry

theorem goldberg8XXII1_faces : FaceData goldberg8XXII1 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)] := by sorry

theorem goldberg8XXIII1_faces : FaceData goldberg8XXIII1 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)] := by sorry

theorem goldberg8V_faces (lam : ℝ) (hl : 0 < lam) : FaceData (goldberg8V lam) 6 8 12 [(3, 8)] [(4, 6), (3, 0)] := by sorry

theorem goldberg8VI0_image_faces (A : Space ≃L[ℝ] Space) : FaceData (A '' goldberg8VI0) 8 8 14 [(4, 4), (3, 4)] [(4, 4), (3, 4)] := by sorry

theorem goldbergCut_faces : ∀ q ∈ ([(goldberg8VIII, 10, 8, 16, [(6, 1), (5, 0), (4, 5), (3, 2)], [(4, 2), (3, 8)]), (goldberg8IXa, 12, 8, 18, [(6, 2), (5, 0), (4, 6), (3, 0)], [(3, 12)]), (goldberg8X, 10, 8, 16, [(6, 1), (5, 0), (4, 5), (3, 2)], [(5, 1), (4, 0), (3, 9)]), (goldberg8XI, 9, 8, 15, [(5, 1), (4, 4), (3, 3)], [(5, 1), (4, 1), (3, 7)]), (goldberg8XII, 8, 8, 14, [(4, 4), (3, 4)], [(4, 4), (3, 4)]), (goldberg8XIII, 9, 8, 15, [(5, 1), (4, 4), (3, 3)], [(4, 3), (3, 6)]), (goldberg8XIV, 10, 8, 16, [(6, 1), (5, 0), (4, 5), (3, 2)], [(4, 2), (3, 8)]), (goldberg8XV, 11, 8, 17, [(6, 1), (5, 2), (4, 3), (3, 2)], [(4, 1), (3, 10)]), (goldberg8XVI, 10, 8, 16, [(6, 1), (5, 2), (4, 1), (3, 4)], [(4, 2), (3, 8)]), (goldberg8XVII, 12, 8, 18, [(6, 1), (5, 4), (4, 1), (3, 2)], [(3, 12)]), (goldberg8XVIII, 10, 8, 16, [(6, 1), (5, 2), (4, 1), (3, 4)], [(4, 2), (3, 8)]), (goldberg8XIX, 12, 8, 18, [(5, 4), (4, 4), (3, 0)], [(3, 12)]), (goldberg8XX, 12, 8, 18, [(6, 2), (5, 0), (4, 6), (3, 0)], [(3, 12)]), (goldberg8XXVII, 11, 8, 17, [(5, 3), (4, 4), (3, 1)], [(4, 1), (3, 10)]), (goldberg8XXXI, 10, 8, 16, [(5, 1), (4, 6), (3, 1)], [(4, 2), (3, 8)]), (goldberg8XXXII, 9, 8, 15, [(5, 1), (4, 4), (3, 3)], [(4, 3), (3, 6)]), (goldberg8XXXIII, 9, 8, 15, [(5, 2), (4, 2), (3, 4)], [(4, 3), (3, 6)]), (goldberg8XXXIV, 8, 8, 14, [(5, 1), (4, 2), (3, 5)], [(4, 4), (3, 4)]), (goldberg8XXXV, 7, 8, 13, [(4, 2), (3, 6)], [(4, 5), (3, 2)]), (goldberg7XXXVI, 8, 7, 13, [(4, 5), (3, 2)], [(4, 2), (3, 6)])] : List (Set Space × ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))), FaceData q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by sorry

theorem goldbergFam_faces : (∀ (V : Fin 6 → ℝ × ℝ) (H : ℝ), 0 < H → ConvexPos6 V → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (hexPrism V H)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (p q e1 e2 : ℝ), 0 < p → p < 1 → 0 < q → q < 1 → 0 < e1 → 0 < e2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (hexGableFam p q e1 e2)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (c t : ℝ), 0 < c → 0 ≤ t → t < 2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8I1fam c t)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (c t : ℝ), 0 < c → 0 ≤ t → t < 8 / 3 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8I2fam c t)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (e1 e2 : ℝ), 0 < e1 → 0 < e2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (gableFam e1 e2)) 12 8 18 [(5, 4), (4, 4), (3, 0)] [(3, 12)]) ∧ (∀ (p q s : ℝ), 0 < p → p < 1 → 0 < q → q < 1 → 0 < s → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (fusedFam p q s)) 8 8 14 [(4, 4), (3, 4)] [(4, 4), (3, 4)]) ∧
    (∀ (r : ℝ), 0 < r → r < 1 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (beeFam r ∩ beeHalf)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧ (∀ (a b u w L : ℝ), 0 < a → 0 < b → 0 < u → 0 < w → 0 < L → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8IX a b u w L)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (p1 q1 p2 q2 : ℝ), 0 < p1 → 0 < q1 → 0 < p2 → 0 < q2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (cell12aFam p1 q1 p2 q2 ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0})) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (h : ℝ), 1 < h → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (cell13Fam h ∩ t13cone)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧ (∀ (c L : ℝ), 1 < c → c < 2 → 0 < L → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (trap12VFam c L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0})) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧
    (∀ (f H1 H2 : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join21Fam f H1 H2)) 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)]) ∧ (∀ (f H1 H2 d : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → 0 < d → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join21iFam f H1 H2 d)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧ (∀ (f H1 H2 : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join22Fam f H1 H2)) 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)]) ∧ (∀ (f H1 H2 d : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → 0 < d → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join22iFam f H1 H2 d)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧ (∀ (f H1 H2 : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join23Fam f H1 H2)) 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)]) ∧ (∀ (f H1 H2 d : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → 0 < d → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join23iFam f H1 H2 d)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧
    (∀ (f H h : ℝ), 0 < f → f < 1 / 2 → 0 < h → h < H → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8XXIV f H h)) 11 8 17 [(6, 2), (5, 2), (4, 0), (3, 4)] [(4, 1), (3, 10)]) ∧ (∀ (f H h : ℝ), 0 < f → f < 1 / 2 → 0 < h → h < H → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8XXV f H h)) 11 8 17 [(6, 2), (5, 2), (4, 0), (3, 4)] [(4, 1), (3, 10)]) ∧ (∀ (f H h : ℝ), 0 < f → f < 1 / 2 → 0 < h → h < H → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8XXVI f H h)) 11 8 17 [(6, 2), (5, 2), (4, 0), (3, 4)] [(4, 1), (3, 10)]) ∧ (∀ (f H h : ℝ), 0 < f → f < 1 / 3 → 0 < h → h * (2 - 3 * f) = H → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8XXVII0 f H h)) 9 8 15 [(5, 2), (4, 2), (3, 4)] [(4, 3), (3, 6)]) := by sorry

end Octahedra

end GoldbergRevisited
