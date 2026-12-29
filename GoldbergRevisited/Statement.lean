module

public import Mathlib

@[expose] public section

/-!
# Goldberg Revisited: the definitions of the statements (copied from Challenge.lean)

All the definitions of `Challenge.lean`, copied word for word, in the same order and context, in this one
module: Lean names the auxiliary proof terms of a file after the first definition that needs one and reuses them,
so the comparator accepts the library only when the whole definitions block is one verbatim copy
(`scripts/compare_statements.py` checks this).

A solid `P` in Euclidean 3-space *fills space* (`FillsSpace P`) when some family of isometries of space
(rotations, reflections and translations), indexed by a countable type, carries `P` to copies that form a tiling
(`IsTiling`): `P` is a convex body (compact, convex, non-empty interior), and the copies cover space, have pairwise
disjoint interiors, and are locally finite (every bounded set meets only finitely many copies).

The first piece: the centre pyramid of the unit cube, with square base the face `z = 0` and apex the centre
`(1/2, 1/2, 1/2)`. Six of them make the cube: M. Goldberg, "The space-filling pentahedra", J. Combin. Theory A 13
(1972) 437–443, p. 441, "exploding a cube from its center into six square pyramids".

## The families 5-II-0, 5-III, 5-IV, 5-V, 5-VI-0, 5-VII and the TRD trapezoid pyramid

Two of Goldberg's families of space-filling pentahedra (M. Goldberg, "The space-filling pentahedra",
J. Combin. Theory A 13 (1972) 437–443, Table II), each as a set of corners depending on real parameters.

* `goldberg5II0 p q s` (Goldberg's 5-II-0, trapezoidal pyramid): the right prism over the rhombus with half-diagonals
  `p` (along `x`) and `q` (along `y`), cut by the planes `z = s x` and `z = 2 s p - s x` (the second the image of the
  first under the half-turn about the line `y = 0, z = s p`), is halved by its diagonal plane `y = 0`; this is
  Goldberg's 5-II-1 with the height chosen so that the two cuts meet on the edge `x = p`, which makes the piece a
  pyramid: apex `C = (p, 0, s p)` over the trapezoid `A, B, E, D` with parallel sides `AD = 4 s p` and `BE = 2 s p`.
  Corners `A (-p, 0, -s p)`, `B (0, q, 0)`, `C (p, 0, s p)`, `D (-p, 0, 3 s p)`, `E (0, q, 2 s p)`. Goldberg's range:
  every rhombus and every slope, `p, q, s > 0`. The rhombus angle at `A` is `2 arctan (q / p)`.
* `goldberg5III r s` (Goldberg's 5-III, rhombic pyramid): the rhombohedron with edge vectors `u = (r, s, s)`,
  `v = (s, r, s)`, `w = (s, s, r)` at the origin, exploded from its centre into six face pyramids; the piece is the
  pyramid with apex the centre `(u + v + w) / 2` over the face `0, u, u + v, v`. The edges have equal lengths and
  equal pairwise dot products `2 r s + s²`, so the rhombohedron has threefold symmetry about its body diagonal
  `x = y = z` (a trigonal rhombohedron); every trigonal rhombohedron is similar to one of these, and it is
  non-degenerate exactly when `r ≠ s` and `r + 2 s ≠ 0` (the determinant is `(r - s)² (r + 2 s)`).
  `r = 1, s = 0` is the centre pyramid of the unit cube.
* `trdTrapezoidPyramid`: the trapezoid pyramid of the trapezo-rhombic dodecahedron (TRD), half of the TRD study's
  shape (c) by its mirror plane through `A, F, G`. Its corners in the TRD frame are `A (0, 0, 0)`, `B (1, -2, -1)`,
  `C (1, -2, 1)`, `F (2, -1, -2)`, `G (2, -1, 2)`, with Gram matrix `e₁·e₁ = e₂·e₂ = 1/9`, `e₁·e₂ = 1/18`,
  `e₃·e₃ = 1/24`, `e₃ ⟂ e₁, e₂`; with `e₁ = (1/3, 0, 0)`, `e₂ = (1/6, √3/6, 0)`, `e₃ = (0, 0, √6/12)` (this Gram
  matrix) the corners are as below.
* `goldberg5IV r s` (Goldberg's 5-IV, rhombic pyramid, one third of a rhombohedron): the trigonal rhombohedron with
  edge vectors `u = (r, s, s)`, `v = (s, r, s)`, `w = (s, s, r)` cut into three pyramids from its 3-fold vertex `0`
  to the three faces at the opposite vertex `u + v + w`; the piece is the pyramid with apex `E = 0` over the face
  `A = u + v + w`, `B = w + u`, `C = w`, `D = w + v`. Non-degenerate exactly when `r ≠ s` and `r + 2 s ≠ 0`.
  `r = 1, s = 0`: one third of the unit cube.
* `goldberg5V` (Goldberg's 5-V, truncated prism): half of the regular sphenoid (Sommerville No. 1) with corners
  `(-1, 0, 0)`, `(1, 0, 0)`, `(0, -1, 1)`, `(0, 1, 1)` (two opposite edges of length 2, four of length `√3`), cut by
  the plane `z = 1/2` midway between the two edges of length 2: corners `A (-1, 0, 0)`, `B (-1/2, 1/2, 1/2)`,
  `C (-1/2, -1/2, 1/2)`, `D (1, 0, 0)`, `E (1/2, 1/2, 1/2)`, `F (1/2, -1/2, 1/2)`.
* `goldberg5VI0` (Goldberg's 5-VI-0, pyramid): `goldberg5V` cut by the plane `x = y` through its 2-fold axis:
  corners `A (-1, 0, 0)`, `B (-1/2, 1/2, 1/2)`, `C (-1/2, -1/2, 1/2)`, `D (0, 0, 0)`, `E (1/2, 1/2, 1/2)`.
* `goldberg5VII` (Goldberg's 5-VII, truncated prism): `goldberg5V` cut by its mirror plane `y = 0`: corners
  `A (-1, 0, 0)`, `B (-1/2, 0, 1/2)`, `C (-1/2, 1/2, 1/2)`, `D (1, 0, 0)`, `E (1/2, 0, 1/2)`, `F (1/2, 1/2, 1/2)`.

## The remaining pentahedra

The pieces of M. Goldberg, "The space-filling pentahedra", J. Combin. Theory A 13 (1972) 437–443, Table II
(5-I to 5-X) and "The space-filling pentahedra II", J. Combin. Theory A 17 (1974) 375–378, Table II part 3
(5-XI to 5-XIV), each the convex hull of its corners, with Goldberg's free parameters as real variables (the
constructions and letters of the study `2026-12-05-goldberg-revisited`, `scripts/pentahedra.py`).

* `goldberg5I b₁ c₁ c₂ d₁ d₂ d₃` (5-I, triangular prism): base `0, (b₁, 0, 0), (c₁, c₂, 0)`, lateral edge
  `(d₁, d₂, d₃)`; every triangular prism is congruent to one of these.
* `goldberg5II1 p q s h₀` (5-II-1, truncated prism): the right prism over the rhombus with half-diagonals `p`
  (along `x`) and `q` (along `y`), cut by the planes `z = s x` and `z = 2 h₀ - s x` and halved by the diagonal plane
  `y = 0`; `h₀ = s p` gives 5-II-0.
* `goldberg5VI1 k` (5-VI-1, truncated prism): 5-V cut by the plane `x = k y` through its 2-fold axis (`k = 1` gives
  5-VI-0).
* `goldberg5VIII1 h c W`, `goldberg5VIII0 h c` (5-VIII-1, 5-VIII-0; Goldberg 1972, Fig. 1): a quarter of the prism
  over the isosceles trapezoid `0 ≤ z ≤ h`, `c z ≤ x ≤ W - c z` (`c = cot θ`, `θ` the base angle) between `y = 0` and
  `y = h` (square end view): the vertical cut `x - c y = W/2 - h c/2` through the centre, then the diagonal plane
  `y + z = h` of the end square. `W = 3 h c` gives 5-VIII-0.
* `goldberg5IX a` (5-IX, trapezoidal pyramid): the centre pyramid of the cube `[-1, 1]³` over the face `z = -1`,
  cut by the vertical plane through its apex and the points `(-1, 1 - a, -1)`, `(1, a - 1, -1)`.
* `goldberg5X t` (5-X, trapezoidal pyramid): the pyramid with apex `0` over the face `w + span(u, v)` of the
  rhombohedron `u, v, w = (-1, 1, 1), (1, -1, 1), (1, 1, -1)` (5-IV with `r, s = -1, 1`), cut through its apex and
  altitude by the plane through `(1 - t, 1 + t, 1 - t)` and `(1 + t, 1 - t, t - 1)`.
* The 1974 pieces lie in the column over the equilateral triangle `O₁ = (0, 0)`, `O₂ = (1, 0)`,
  `O₃ = (1/2, √3/2)` (edge `e = 1`); a point `(O, z)` is written `(x, y, z)`.
  `goldberg5XII a h` (5-XII, truncated prism): corners at heights `0, a, 2a` and `3a + h, a + h, 2a + h` over
  `O₁, O₂, O₃` (Goldberg's family-1 tetrahedron `A D C' D'` with `AD'` lengthened by `h`, and `BE'`, `CF'` of length
  `h`). `goldberg5XIII1 a h k`, `goldberg5XIII0 a h` (5-XIII-1, 5-XIII-0): 5-XII halved through its 2-fold axis by
  the plane meeting `BE'` at height `a + h - k` and `CF'` at height `2a + k`. `goldberg5XIV1 p q f`,
  `goldberg5XIV0 p q` (5-XIV-1, 5-XIV-0): corners at heights `0, p, p + q` and `2p + q + f, 2p + 2q + f, p + q + f`.
  `goldberg5XI a l` (5-XI, truncated pyramid): the family-1 tetrahedron `A (O₁, 0)`, `D (O₂, a)`, `C' (O₃, 2a)`,
  `D' (O₁, 3a)` cut through its 2-fold axis by the plane through `B` on `AC'` with `C'B = l · C'A`.

## Part II: the hexahedra

Michael Goldberg tabulated the convex space-filling hexahedra in "On the space-filling hexahedra", Geom. Dedicata 6
(1977) 99–108 (table pp. 100–103, constructions §§3–10), with three entries first in "Several new space-filling
polyhedra", Geom. Dedicata 5 (1976) 517–523, and added 6-XXI in "Some overlooked convex polyhedral space-fillers",
Geom. Dedicata 9 (1980) 375–379. Each piece below is the convex hull of its corners, as rebuilt exactly from his
constructions in the study `2026-12-05-goldberg-revisited` (`scripts/hexahedra.py`, `data/hexahedra.json`; the
corners in the order of that study). `FillsSpace` is the definition of Part I (`Statement.lean`): a convex body
whose countably many isometric copies cover space, have pairwise disjoint interiors and are locally finite.

* `goldberg6I b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃` (6-I, quadrilateral prism, 12 edges; 1977 §3): the prism over the convex
  quadrilateral `0, (b₁, 0), (c₁, c₂), (d₁, d₂)` (counterclockwise) with lateral edge `(e₁, e₂, e₃)`; every
  quadrilateral prism is congruent to one of these.
* `goldberg6II0 p q s` (6-II-0, truncated rhombic prism, 11 edges, 1/2 of a rhombic prism; 1977 §3): the right
  prism over the rhombus `(±p, 0)`, `(0, ±q)` between the planes `z = s x` and `z = 2 s p - s x`, the lateral edge at
  `(p, 0)` reduced to zero (`h = 2 s p`); seven corners.
* `goldberg6II1 p q s h` (6-II-1, truncated rhombic prism, 12 edges, 1/2 of a rhombic prism; 1977 §3): the right
  prism over the rhombus `(±p, 0)`, `(0, ±q)` between the planes `z = s x` and `z = h - s x` (`h > 2 s p`).
* `goldberg6III1 X x₀ H m k` (6-III-1, truncated prism, 12 edges, 1/2 of an isosceles trapezoidal prism; 1977 §3):
  the prism along `y` (`-m ≤ y ≤ m`) over the isosceles trapezoid in the `xz`-plane with half-widths `x₀` at `z = 0`
  and `X` at `z = H`, cut through its axis (the `z`-axis) by the plane `x = k y` (`0 ≤ k`, `k m < x₀`): the part
  `x ≥ k y`. `goldberg6III0 X x₀ H m` (6-III-0, 11 edges): the same with `k = x₀ / m`, the plane through the diagonal
  of the narrow face.
* `goldberg6IV1 α β t` (6-IV-1, truncated square prism, 12 edges, 1/4 of a square prism; 1977 §3): the square prism
  over `[-1, 1]²` between the plane `z = α x + β y` and its image under the twist (the quarter-turn about the
  `z`-axis with advance `t`), `t > |α + β| + |α - β|`. `goldberg6IV0 α β` (6-IV-0, 11 edges): `t = 2 α`,
  `α > β > 0`, the shortest lateral edge reduced to zero.
* `goldberg6V1 α β t` (6-V-1, truncated square prism, 12 edges, 1/2 of a square prism; 1977 §3): the same prism
  between the plane and its image two twists later, `t > |α| + |β|`. `goldberg6V0 α β` (6-V-0, 11 edges):
  `t = α + β`, `α, β > 0`.
* `goldberg6XVIII w b c L dx` (6-XVIII, truncated pentagonal prism, 12 edges, 1/2 of a prism; 1977 §4): the prism
  with lateral vector `(dx, 0, L)` (right for `dx = 0`, inclined along the base edge otherwise) over the house pentagon
  `(w, 0)`, `(w, b)`, `(0, b + c)`, `(-w, b)`, `(-w, 0)`, halved through its 2-fold axis (the line `x = dx / 2`, `z = L / 2`) by the plane through
  the wall edge `x = -w` of the bottom pentagon and the wall edge `x = dx + w` of the top pentagon, the part containing the
  bottom pentagon (the only plane through the axis giving hexahedra; study finding 8).
* `goldberg6VI` (6-VI, double triangular pyramid, 1/4 of the cube `[-1, 1]³`): a cube vertex, its three
  neighbours, the centre (the drawing; the 1977 text p. 104 gives this division under the symbol 6-X).
* `goldberg6VII r s` (6-VII, ungulated quadrilateral prism, 1/6 of a rhombohedron; 1977 §4): the trigonal
  rhombohedron with edge vectors `(r, s, s)`, `(s, r, s)`, `(s, s, r)` at the 3-fold vertex `0`, halved by the plane
  through its centre perpendicular to the 3-fold axis, the half cut by the three half-planes through the axis and
  the edges at the 3-fold vertex; one of the three parts.
* `goldberg6VIII r s a` (6-VIII, ungulated quadrilateral pyramid, 11 edges, 1/6 of a rhombohedron; 1977 §4): the
  half (cut by the plane through the centre perpendicular to the 3-fold axis) of the rhombohedron with edge vectors
  `(r, s, s)`, `(s, r, s)`, `(s, s, r)`, cut by three half-planes about the axis, the first through
  `d = (1, a, -1 - a)`, `a > 0` (the half-planes do not cut the small triangles).
* `goldberg6IX` (6-IX, double triangular pyramid, 1/12 of the cube; 1977 §4): the two ends of a cube edge, the
  centres of the two faces at it, and the centre of the cube.
* `goldberg6X r s a` (6-X, ungulated quadrilateral pyramid, 10 edges; the drawing, the text p. 104 gives this
  division under 6-VI; the table's "1/4" is 1/3, study finding 2): the rhombohedron with edge vectors `(r, s, s)`,
  `(s, r, s)`, `(s, s, r)` (the cube for `r, s = 1, 0`) cut into three parts by half-planes at 120 degrees about its
  3-fold axis, the first through the direction `(1, a, -1 - a)`, `-1/2 < a < 1` (the half-planes meet the faces at
  the far 3-fold vertex).
* `goldberg6XI m` (6-XI, double triangular pyramid, 1/4 of the space-filling octahedron; 1977 §5): the double
  pyramid of two cube pyramids (square `[-1, 1]²`, apexes `(0, 0, ±1)`) cut by two perpendicular planes through its
  axis, directions `(1, m)` and `(-m, 1)`, `0 ≤ m < 1` (`m = 0` is congruent to 6-IX).
* `goldberg6XII` (6-XII, truncated quadrilateral pyramid, 1/24 of the truncated octahedron with vertices the
  permutations of `(0, ±1, ±2)`; 1977 §6): the centre, the vertex `(0, 1, 2)`, the centres of its three faces and the
  midpoints of its three edges.
* `goldberg6XIII` (6-XIII, ungulated quadrilateral pyramid, 1/12 of the 16-faced space-filler; 1977 §7): the
  16-faced cell (the Voronoi cell of the diamond structure), its seven-faced part over one hexagon, cut by the
  half-planes through the cap apexes.
* `goldberg6XIV a` (6-XIV, ungulated quadrilateral pyramid, 11 edges, 1/12 of the 16-faced space-filler; 1977 §7;
  11 edges, not 12: study finding 5): the seven-faced part of the 16-faced cell (half of the rhombohedron
  `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)`) cut by three half-planes about its axis, the first from
  `d = (-1, 1 + a, -a)` (in the parent's edge basis, before the swap of `y` and `z`), `-1 < a < 0`.
* `goldberg6XV a h ζ` (6-XV, doubly truncated prism, 1/2 of 5-XII; 1977 §8): 5-XII (`goldberg5XII a h`) cut through
  its axis Y-Y by the plane meeting the line of `CF` at height `ζ > 2a + h` (of the three lateral edges `AD`, `BE`, `CF` it cuts only `AD`, at its midpoint; it also
  crosses `AB`, `BC`, `DF` and `EF`; the part containing `A`, `C` and `F`); the corners are
  given in the equilateral-prism frame `(u, v, z) ↦ (u + v/2, √3/2 · v, z)`.
* `goldberg6XVI` (6-XVI, double triangular pyramid, the clam: two Sommerville No. 4 tetrahedra joined; 1977 §9,
  1976 §2).
* `goldberg6XVII t` (6-XVII, ungulated quadrilateral pyramid, 1/2 of the clam; 1977 §9, 1976 §3): the clam cut by the
  plane through its axis `x = 0, y = z` with normal `(1, t, -t)`, `t > 0`; the part on the side of `(1, 0, 0)`.
* `goldberg6XIX w c L dx e` (6-XIX, ungulated triangular prism, 1/2 of a prism; 1977 §4): the prism with lateral
  vector `(dx, 0, L)` over the isosceles triangle `(±w, 0)`, `(0, c)`, cut through its axis (the line `x = dx/2`,
  `z = L/2`) by the plane through `(-e, 0, 0)` and `(dx + e, 0, L)` parallel to `y`, `0 < e < w`.
* `goldberg6XX` (6-XX, double triangular pyramid, 1/2 of the diamond-seven; 1977 §10, 1976 §5): the diamond-seven
  halved by the plane through the long diagonal of its rhombus face.
* `goldberg6XX0 lam`: **our reconstruction** of 6-XX-0 (the 1977 text gives no construction for it): 6-XX
  scaled by `lam` along its right-angle edge (the `y` direction); `lam = 1` is 6-XX.
* `goldberg6XXI lam` (6-XXI, frustum of a rhombic pyramid; 1980, Fig. 4): the cube of edge 2 less a corner cube
  (seven unit cubes), compressed or expanded by the factor `lam` along its 3-fold axis `x = y = z`, cut by three
  half-planes through the axis and edges; one of the three parts.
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
