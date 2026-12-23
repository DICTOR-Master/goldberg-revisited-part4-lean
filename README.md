# Goldberg's Space-Filling Octahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1 of DICTO's Part IV paper**, *Goldberg's Space-Fillers Revisited: Knowns
and Unknowns. Part IV: The Octahedra* (draft, 23 December 2026), for the forty-nine rebuilt symbols.

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling octahedra in *On
the space-filling octahedra* (Geom. Dedicata 10 (1981) 323–335): fifty-one symbols, 8-I to 8-XXXVI with their variants,
each a prism over a plane-filling hexagon (Reinhardt, Kershner) or a slice, half, third, quarter or sixth of a solid that
fills space. New: a machine-checked proof that **every rebuilt symbol fills space**, under the strict definition of
Parts I to III (compact convex body with non-empty interior, countably many isometric copies, cover, pairwise disjoint
interiors, locally finite). Question answered: does every octahedron of Goldberg's table that can be rebuilt fill
space? Yes, for the forty-nine rebuilt symbols, as stated; 8-XXX and 8-XXXVI are open (not found).

This entry extends DICTO's Part I to Part III entries: their definitions and library are carried over unchanged; the
Part I and II definitions open the definitions block of `Challenge.lean`, the Part IV definitions follow in the
namespace `GoldbergRevisited.Octahedra` (copied word for word in `GoldbergRevisited/Statement4.lean`).

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

81 theorems in `Challenge.lean` (statements, `sorry`) and `Solution.lean` (proofs from the library):

- `goldberg8I_fillsSpace`: 8-I: the right prism over a hexagon of the first family (Reinhardt type 1), not centrally symmetric; one member.
- `goldberg8II_fillsSpace`: 8-II: the right prism over a hexagon of the second family only; one member.
- `goldberg8III_fillsSpace`: 8-III: the right prism over a hexagon of the third family (angles 120 degrees at B, D, F), in the triangular frame; one member.
- `goldberg8I1_fillsSpace`: 8-I-1 (Goldberg's Fig. 1): the segment of the column over the regular hexagon between the cutting planes P_0 and P_1; one member (t = 1, rise 2).
- `goldberg8I2_fillsSpace`: 8-I-2: the segment between P_0 and P_2; one member (t = 1, rise 4).
- `goldberg8I1fam_fillsSpace`: 8-I-1 for every rise 2c > 0 and every tilt ct with 0 <= t < 2 (the critical tilt); the tiling certificate is linear in t.
- `goldberg8I2fam_fillsSpace`: 8-I-2 for every rise 4c > 0 and every tilt ct with 0 <= t < 8/3.
- `goldberg8XXII_fillsSpace`: 8-XXII: the join of two 7-XXVIII pinwheel pieces of different heights; one member.
- `goldberg8XXIII_fillsSpace`: 8-XXIII: the join of two 7-XXIX pinwheel pieces of different heights; one member.
- `goldberg8XXII1_fillsSpace`: 8-XXII-1: 8-XXII with a prism over the quadrilateral inserted; one member.
- `goldberg8XXIII1_fillsSpace`: 8-XXIII-1: 8-XXIII with a prism over the quadrilateral inserted; one member.
- `goldberg8IIs_fillsSpace`: 8-II-s and 8-II-s-0: the halves of a symmetric member of 8-II by every plane through its 2-fold axis (normal (-a1 t, a0 t, r)), every t, r not both zero.
- `goldberg8IIIs_fillsSpace`: 8-III-s and 8-III-s-0: the halves of 8-III by every plane through its 2-fold axis.
- `goldberg8IV_fillsSpace`: 8-IV: every half by a central plane of every right or inclined prism over a centrally symmetric hexagon with a mirror line.
- `goldberg8V_fillsSpace`: 8-V: the square bipyramid stretched by every lam > 0 along its 3-fold axis.
- `goldberg8XXIX_fillsSpace`: 8-XXIX: every central half of every 8-V.
- `goldberg8VI0_fillsSpace`: 8-VI-0: the fused prisms, one member.
- `goldberg8VI0_image`: 8-VI-0: every image under an invertible linear map (the tiling is a lattice tiling by translations).
- `goldberg8VII1_fillsSpace`: 8-VII-1: every half of the capped cube through its axis.
- `goldberg8VII2_fillsSpace`: 8-VII-2: every half of the capped double cube through its axis.
- `goldberg8VII3_fillsSpace`: 8-VII-3: every half of the capped half-cube through its axis.
- `goldberg8VIII_fillsSpace`: 8-VIII: half of the double bee-cell by its mirror x = y, one member.
- `goldberg8VIII_image`: 8-VIII: every image under an invertible linear map commuting with the mirror x <-> y.
- `goldberg8IX_fillsSpace`: 8-IX: half of 12-II through four edges, every a, b, u, w > 0, L >= 0 (equal caps).
- `goldberg8IXa_fillsSpace`: 8-IX from 12-II with unequal caps, one member.
- `goldberg8IXa_image`: 8-IX with unequal caps: every image under a times a 2x2 map of the (y, z)-plane, a (ps - qr) != 0.
- `goldberg8X_fillsSpace`: 8-X, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XI_fillsSpace`: 8-XI, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XII_fillsSpace`: 8-XII, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XIII_fillsSpace`: 8-XIII, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg13III_fillsSpace`: 13-III (the parent of 8-XIV), one member in the triangular frame.
- `goldberg13III_image`: 13-III: every image under diag(a, a, c), a, c != 0.
- `goldberg8XIV_fillsSpace`: 8-XIV: a third of 13-III, one member.
- `goldberg8XIV_image`: 8-XIV: every image under diag(a, a, c).
- `goldberg8XV_fillsSpace`: 8-XV, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XVI_fillsSpace`: 8-XVI, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XVII_fillsSpace`: 8-XVII, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XVIII_fillsSpace`: 8-XVIII, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XIX_fillsSpace`: 8-XIX, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XX_fillsSpace`: 8-XX, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XX_image`: 8-XX: every image under diag(a, a, c).
- `goldberg8XXI_fillsSpace`: 8-XXI, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XXI_image`: 8-XXI: every image under diag(a, a, c).
- `goldberg8XXI1_fillsSpace`: 8-XXI-1, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XXI1_image`: 8-XXI-1: every image under diag(a, a, c).
- `goldberg8XXIV_fillsSpace`: 8-XXIV: every slice 0 < h <= H of 7-XXVII, 0 <= f <= 1/2.
- `goldberg8XXV_fillsSpace`: 8-XXV: every slice of 7-XXVIII.
- `goldberg8XXVI_fillsSpace`: 8-XXVI: every slice of 7-XXIX.
- `goldberg8XXVII_fillsSpace`: 8-XXVII, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XXVII0_fillsSpace`: 8-XXVII-0: every hexagonal cut of 7-XXIX.
- `goldberg8XXVIII_fillsSpace`: 8-XXVIII: every half of the symmetric pentagonal prism of every height through its 2-fold axis.
- `goldberg8XXXI_fillsSpace`: 8-XXXI, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XXXII_fillsSpace`: 8-XXXII, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XXXIII_fillsSpace`: 8-XXXIII, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XXXIV_fillsSpace`: 8-XXXIV, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8XXXV_fillsSpace`: 8-XXXV, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg7XXXVI_fillsSpace`: 7-XXXVI, as rebuilt (one member: the construction has no free parameter in the paper).
- `goldberg8VIfam_image`: 8-VI for every member: ridge heights e1, e2 > 0 and every invertible linear image of the cell, so every gabled parallelepiped and in particular every gabled rhombohedron. The proof follows the structure of the tiling (translates fill a grooved slab; half-turns about the middle lines of the strips stack the slabs) and lists no neighbours. The one member `goldberg8VI` of the face data is the member e1 = e2 = 1/3 in the 60-degree rhombohedron with edge vectors (0, 1, 1), (1, 0, 1), (1, 1, 0) (`gfGable_eq_image` in `GoldbergRevisited/P4GableFam.lean`).
- `goldberg8VI0fam_image`: 8-VI-0 for every member (ridge offsets 0 < p, q < 1, depth s > 0) and every invertible linear image.
- `goldberg8VIIIfam_fillsSpace`: 8-VIII for every cap ratio 0 < r < 1: half of the double bee-cell, in the triangular frame.
- `goldberg8IXfam_image`: 8-IX for every member of 12-II with unequal caps (slopes p1, q1, p2, q2 > 0), every image under x -> a x times a map of the (y, z)-plane.
- `goldberg13IIIfam_image`: 13-III for every layer height h > 1, every image under diag(a, a, c).
- `goldberg8XIVfam_image`: 8-XIV (a third of 13-III) for every layer height h > 1, every image under diag(a, a, c).
- `goldberg8XXfam_image`: 8-XX for every member of 12-V (plan 1 < c < 2, height L > 0), every image under diag(a, a, k).
- `goldberg8XXIfam_image`: 8-XXI for every pinwheel parameter 0 < f < 1/2 and heights H1, H2 > 0, every image under diag(a, a, k).
- `goldberg8XXI1fam_image`: 8-XXI-1 for every f, H1, H2 and inserted prism height d > 0, every image under diag(a, a, k).
- `goldberg8I_faces`: 8-I: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8II_faces`: 8-II: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8III_faces`: 8-III: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8I1_faces`: 8-I-1: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8I2_faces`: 8-I: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8VI_faces`: 8-VI: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8VI0_faces`: 8-VI-0: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8XXI_faces`: 8-XXI: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8XXI1_faces`: 8-XXI-1: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8XXII_faces`: 8-XXII: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8XXIII_faces`: 8-XXIII: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8XXII1_faces`: 8-XXII-1: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8XXIII1_faces`: 8-XXIII-1: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8V_faces`: 8-V for every stretch lam > 0: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.
- `goldberg8VI0_image_faces`: 8-VI-0 for every invertible linear image: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg's face-vertex formula.

Not formalised: the inclined prisms over the three hexagon families (as in Part III); the parameter families of 8-XXII, 8-XXIII and their -1 forms (one member each); 8-XXX and 8-XXXVI (not found; Section 6 of the paper); the faces of the pieces given as cuts of a parent (no lemma here for the corners of a convex hull cut by a plane); the Federico numbers (symmetry and spanning trees of the edge graph: exact Python checks, not Lean); whether Goldberg's list is complete (open); the identification of each rebuilt solid with Goldberg's drawing (Table 1 and Section 4 of the paper give the reading).

## Checking

`lake build` builds the library, `Challenge` and `Solution`; `python3 scripts/compare_statements.py Challenge.lean
Solution.lean .` checks that the statements and definitions agree word for word; `scripts/verify-comparator.sh` runs
the comparator. Axioms: only `propext`, `Classical.choice`, `Quot.sound`.

The statements and proofs were written with an AI agent (Claude Code, Opus); no independent human line-by-line audit; the
paper has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Credits

Goldberg (1974, 1978, 1979, 1981) for the pieces and constructions; Reinhardt and Kershner for the hexagon families;
Stein and Federico as cited in the paper. Mathlib and the Lean FRO toolchain.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
