"""Part IV (23 Dec 2026; revised 24 and 29 Dec 2026): write formalization.yaml, CLAIMS.md and README.md of goldberg-revisited-part4-lean from the theorem
list of make_entry.py (run make_entry.py first, in the entry directory). With Claude (Anthropic)."""
import re, json
T = json.load(open('comparator.json'))['theorem_names']
short = [t.split('.')[-1] for t in T]
def sym(n):
    m = re.match(r'goldberg(\d+)([IVX]+)(s|a|0|1|2|3|sym)?(\d?)_', n)
    return n
NOTE = {
 'goldberg8VIfam_image': '8-VI for every member: ridge heights e1, e2 > 0 and every invertible linear image of the cell, so every gabled parallelepiped and in particular every gabled rhombohedron. The proof follows the structure of the tiling (translates fill a grooved slab; half-turns about the middle lines of the strips stack the slabs) and lists no neighbours. The one member `goldberg8VI` of the face data is the member e1 = e2 = 1/3 in the 60-degree rhombohedron with edge vectors (0, 1, 1), (1, 0, 1), (1, 1, 0) (`gfGable_eq_image` in `GoldbergRevisited/P4GableFam.lean`, a library lemma outside the compared theorems; the compared face data `goldberg8VI_faces` is for that one member).',
 'goldberg8VI0fam_image': '8-VI-0 for every member (ridge offsets 0 < p, q < 1, depth s > 0) and every invertible linear image.',
 'goldberg8VIIIfam_fillsSpace': '8-VIII for every cap ratio 0 < r < 1: half of the double bee-cell, in the triangular frame.',
 'goldberg8IXfam_image': '8-IX for every member of 12-II with unequal caps (slopes p1, q1, p2, q2 > 0), every image under x -> a x times a map [[p, q], [r, s]] of the (y, z)-plane, a (ps - qr) != 0.',
 'goldberg13IIIfam_image': '13-III for every layer height h > 1, every image under diag(a, a, c), a, c != 0.',
 'goldberg8XIVfam_image': '8-XIV (a third of 13-III) for every layer height h > 1, every image under diag(a, a, c), a, c != 0.',
 'goldberg8XXfam_image': '8-XX for every member of 12-V (plan 1 < c < 2, height L > 0), every image under diag(a, a, k), a, k != 0.',
 'goldberg8XXIfam_image': '8-XXI for every pinwheel parameter 0 < f < 1/2 and heights H1, H2 > 0, every image under diag(a, a, k), a, k != 0.',
 'goldberg8XXI1fam_image': '8-XXI-1 for every f, H1, H2 and inserted prism height d > 0, every image under diag(a, a, k), a, k != 0.',
 'goldberg8I_fillsSpace': "8-I: the right prism over a hexagon of the first family (Reinhardt type 1), not centrally symmetric; one member (every member: `goldberg8Ifam_image`).",
 'goldberg8II_fillsSpace': "8-II: the right prism over a hexagon of the second family only; one member (every member: `goldberg8IIfam_fillsSpace`).",
 'goldberg8XXVIIhex_fillsSpace': "8-XXVII as Goldberg's figure draws it, the sixth of the hexagonal prism in the caption's first clause: Part III's 7-XXIX with height parameter H (it lies in |z| <= H) in its triangular prism, cut by the regular hexagonal prism of inradius 1/2 with |z| <= H, for every 0 <= f <= 1/2 and H > 0. It is the member h = H of 8-XXVII-0, so the proof is that of `goldberg8XXVII0_fillsSpace`: six copies fill the hexagonal prism, and the hexagonal prisms tile space. The figure's edge graph is that of the members with 0 < f < 1/3, which have 17 edges and the formula 341-1(10) (checked exactly at f = 1/5, 1/4 and 3/10; not Lean statements); at f = 0 and for 1/3 <= f <= 1/2 the cut is another convex solid, which the theorem also covers.",
 'goldberg8III_fillsSpace': "8-III: the right prism over a hexagon of the third family (angles 120 degrees at B, D, F), in the triangular frame; one member (every member: `goldberg8IIIfam_image`).",
 'goldberg8I1_fillsSpace': "8-I-1 (Goldberg's Fig. 1): the segment of the column over the regular hexagon between the cutting planes P_0 and P_1; one member (t = 1, rise 2).",
 'goldberg8I2_fillsSpace': "8-I-2: the segment between P_0 and P_2; one member (t = 1, rise 4).",
 'goldberg8I1fam_fillsSpace': "8-I-1 for every rise 2c > 0 and every tilt ct with 0 <= t < 2 (the critical tilt); the tiling certificate is linear in t.",
 'goldberg8I2fam_fillsSpace': "8-I-2 for every rise 4c > 0 and every tilt ct with 0 <= t < 8/3.",
 'goldberg8XXII_fillsSpace': "8-XXII: the join of two 7-XXVIII pinwheel pieces of different heights; one member (every member: `goldberg8XXIIfam_image`).",
 'goldberg8XXIII_fillsSpace': "8-XXIII: the join of two 7-XXIX pinwheel pieces of different heights; one member (every member: `goldberg8XXIIIfam_image`).",
 'goldberg8XXII1_fillsSpace': "8-XXII-1: 8-XXII with a prism over the quadrilateral inserted; one member (every member: `goldberg8XXII1fam_image`).",
 'goldberg8XXIII1_fillsSpace': "8-XXIII-1: 8-XXIII with a prism over the quadrilateral inserted; one member (every member: `goldberg8XXIII1fam_image`).",
 'goldberg8IIs_fillsSpace': "8-II-s and 8-II-s-0: the halves of a symmetric member of 8-II by every plane through its 2-fold axis (normal (-a1 t, a0 t, r)), every t, r not both zero (every symmetric member: `goldberg8IIsfam_fillsSpace`).",
 'goldberg8IIIs_fillsSpace': "8-III-s and 8-III-s-0: the halves of 8-III by every plane through its 2-fold axis (every symmetric member: `goldberg8IIIsfam_image`).",
 'goldberg8IV_fillsSpace': "8-IV: every half by a central plane of every right or inclined prism over a centrally symmetric hexagon with a mirror line.",
 'goldberg8V_fillsSpace': "8-V: the square bipyramid (corners (+-1, +-1, 0) and (0, 0, +-1)) stretched by every lam > 0 in the direction (1, 1, 1), the direction of the 3-fold axes of the cubic tiling the bipyramid comes from (the bipyramid itself has no 3-fold axis).",
 'goldberg8XXIX_fillsSpace': "8-XXIX: every central half of every 8-V.",
 'goldberg8VI0_fillsSpace': "8-VI-0: the fused prisms, one member.",
 'goldberg8VI0_image': "8-VI-0: every image under an invertible linear map (the tiling uses the lattice translates of the piece and of its point reflection, and both motions commute with every linear map).",
 'goldberg8VII1_fillsSpace': "8-VII-1: every half of the capped cube through its axis.",
 'goldberg8VII2_fillsSpace': "8-VII-2: every half of the capped double cube through its axis.",
 'goldberg8VII3_fillsSpace': "8-VII-3: every half of the capped half-cube through its axis.",
 'goldberg8VIII_fillsSpace': "8-VIII: half of the double bee-cell by its mirror x = y, one member.",
 'goldberg8VIII_image': "8-VIII: every image under an invertible linear map commuting with the mirror x <-> y.",
 'goldberg8IX_fillsSpace': "8-IX: half of 12-II through four edges, every a, b, u, w > 0, L >= 0 (equal caps).",
 'goldberg8IXa_fillsSpace': "8-IX from 12-II with unequal caps, one member.",
 'goldberg8IXa_image': "8-IX with unequal caps: every image under a times a 2x2 map of the (y, z)-plane, a (ps - qr) != 0.",
 'goldberg13III_fillsSpace': "13-III (the parent of 8-XIV), one member in the triangular frame.",
 'goldberg13III_image': "13-III: every image under diag(a, a, c), a, c != 0.",
 'goldberg8XIV_fillsSpace': "8-XIV: a third of 13-III, one member.",
 'goldberg8XIV_image': "8-XIV: every image under diag(a, a, c), a, c != 0.",
 'goldberg8XX_image': "8-XX: every image under diag(a, a, c), a, c != 0.",
 'goldberg8XXI_image': "8-XXI: every image under diag(a, a, c), a, c != 0.",
 'goldberg8XXI1_image': "8-XXI-1: every image under diag(a, a, c), a, c != 0.",
 'goldberg8XX_fillsSpace': "8-XX: half of 12-V by its mirror, one member (every member: `goldberg8XXfam_image`).",
 'goldberg8XXI_fillsSpace': "8-XXI: the join of two 7-XXVII pieces, one member (every member: `goldberg8XXIfam_image`).",
 'goldberg8XXI1_fillsSpace': "8-XXI-1: 8-XXI with a prism inserted, one member (every member: `goldberg8XXI1fam_image`).",
 'goldberg8Ifam_image': "8-I for every member, right or inclined: every hexagon with two opposite sides parallel and equal is an affine image of the unit square with a triangle on its upper and on its lower side (apices over 0 < p, q < 1, heights e1, e2 > 0), and the theorem takes every invertible linear image of the prism of height 1 over it. The proof follows the structure of the tiling (translates fill a wall between two zigzags; half-turns about lines along the lateral edges stack the walls) and lists no neighbours.",
 'goldberg8Is_image': "8-I-s and 8-I-s-0 for every member with the line of symmetry across the two parallel sides (apices (p, 1 + e), (p, -e)): the half of the prism by every plane through its 2-fold axis (normal (0, t, r), t, r not both zero), and every image under diag(a, b, c), a b c != 0, so every right prism over every such hexagon.",
 'goldberg8Is_image2': "8-I-s and 8-I-s-0 for every member with the line of symmetry along the two parallel sides (apices (1/2, 1 + e1), (1/2, -e2)): the half by every plane through the 2-fold axis (normal (t, 0, r)), every image under diag(a, b, c), a b c != 0. A hexagon of the first family with a line of symmetry is of one of these two kinds or centrally symmetric (8-IV).",
 'goldberg8IIfam_fillsSpace': "8-II for every member: the right prism of every height H > 0 over every strictly convex hexagon of the second family, in the normal form `hex2Pts` (six free numbers; every hexagon of the family is congruent to one of these).",
 'goldberg8IIfam_imageX': "8-II for every member leaning along the glide axis: the image of every right prism of the second family under the shear (x, y, z) -> (x + c z, y, z), every c (the glide reflection of `hex2Pts` runs along the first axis). The motions of the layer are taken with linear parts diag(1, 1, 1), diag(1, -1, 1), diag(-1, -1, -1), diag(-1, 1, -1), which commute with the shear.",
 'goldberg8IIfam_imageY': "8-II for every member leaning across the glide axis: the image under the shear (x, y, z) -> (x, y + c z, z), every c (linear parts diag(1, 1, 1), diag(1, -1, -1), diag(-1, -1, -1), diag(-1, 1, 1)).",
 'goldberg8IIsfam_fillsSpace': "8-II-s and 8-II-s-0 for every member: for every hexagon of the second family that a reflection in a line (through (x0, y0), unit direction (cx, sx)) maps to itself, the half of the right prism by every plane through the 2-fold axis, that line at mid-height.",
 'goldberg8IIIfam_image': "8-III for every member: the right prism over every strictly convex hexagon of the third family (`hex3Pts`, two free numbers, in the triangular frame), every image under diag(a, a, k), a, k != 0, so every size and every height.",
 'goldberg8IIIsfam_image': "8-III-s and 8-III-s-0 for every member: the hexagons of the third family with a line of symmetry through the corners A and D (A = (1 - 2s, s) in the triangular frame; a line of symmetry of a hexagon of the third family is of this kind after renaming the corners), the half by every plane through the 2-fold axis, every image under diag(a, a, k), a, k != 0.",
 'goldberg8XXIIfam_image': '8-XXII for every pinwheel parameter 0 < f < 1/2 and heights H1, H2 > 0, in the triangular frame, every image under diag(a, a, k), a, k != 0.',
 'goldberg8XXII1fam_image': '8-XXII-1 for every f, H1, H2 and inserted prism height d > 0, every image under diag(a, a, k), a, k != 0.',
 'goldberg8XXIIIfam_image': '8-XXIII for every pinwheel parameter 0 < f < 1/2 and heights H1, H2 > 0, in the triangular frame, every image under diag(a, a, k), a, k != 0.',
 'goldberg8XXIII1fam_image': '8-XXIII-1 for every f, H1, H2 and inserted prism height d > 0, every image under diag(a, a, k), a, k != 0.',
 'goldberg8XXIV_fillsSpace': "8-XXIV: every slice 0 < h <= H of 7-XXVII, 0 <= f <= 1/2.",
 'goldberg8XXV_fillsSpace': "8-XXV: every slice 0 < h <= H of 7-XXVIII, 0 <= f <= 1/2.",
 'goldberg8XXVI_fillsSpace': "8-XXVI: every slice 0 < h <= H of 7-XXIX, 0 <= f <= 1/2.",
 'goldberg8XXVII0_fillsSpace': "8-XXVII-0: every hexagonal cut of 7-XXIX (by the regular hexagonal prism of inradius 1/2 and height 2h), 0 < h <= H, 0 <= f <= 1/2.",
 'goldbergFam_faces': "the families whose kinds of face do not change with the parameters, for every member and every invertible linear image of it: the prism over every strictly convex hexagon (so 8-I, 8-II and 8-III, right or inclined: twelve corners, eight faces, eighteen edges); 8-I in the form `hexGableFam`; 8-I-1 and 8-I-2 for every rise and every tilt below the critical one; 8-VI (four pentagons and four quadrilaterals for all ridge heights); 8-VI-0; 8-VIII, 8-IX (equal caps with L > 0, and unequal caps), 8-XIV and 8-XX, each a cell cut by a fixed plane, the corner list proved equal to the cut for every member; 8-XXI to 8-XXIII and their -1 forms; the slices 8-XXIV, 8-XXV and 8-XXVI for 0 < f < 1/2 and 0 < h < H (eleven corners, seventeen edges, 2204-1(10)), each cut by the slab in coordinates with H = 1 and moved by a diagonal map; and 8-XXVII-0 for 0 < f < 1/3 on the curve h (2 - 3f) = H, where the hexagonal cut removes the bottom prism exactly (nine corners, fifteen edges, 224-36; at the members off this curve tried on an exact grid, the cut `goldberg8XXVII0 f H h` has other kinds of face). Corners, face planes and the slack of each corner at each plane are polynomials in the parameters: on a face the slack is zero as an identity, off it positive by the hypotheses; the counts and Goldberg's face-vertex formula then follow from the incidence table. The pieces in the triangular frame (8-I-1, 8-I-2 apart) are stated there; `hexMap` is one of the linear maps.",
 'goldbergCut_faces': "the twenty pieces given as cuts of a cell (8-VIII, 8-IX with unequal caps, 8-X to 8-XX (one member each), 8-XXVII, 8-XXXI to 8-XXXV, and 7-XXXVI, the seven-faced third of the quarter of 16-I): for each, the corner list is proved equal to the cut, one plane at a time, with `convexHull_inter_halfSpace` (a convex hull cut by a half-space is the hull of the kept corners and the crossing points) and one convex-combination certificate for each pair of corners on opposite sides of the plane; then the corners, face planes and every incidence, the number of faces, the number of edges, Euler, and Goldberg's face-vertex formula. 8-XIII is cut in rational coordinates and moved by diag(sqrt 2, sqrt 2, 1); 8-XIV is cut in the triangular frame.",
 'goldberg8XXX_fillsSpace': "8-XXX, rebuilt from Goldberg's drawing (p. 334; his text gives no construction): the member z9 = -3/4 read from the drawing, for every length L > 0 of the hexagonal column. The compared statement is that this solid, the hull of twelve corners, fills space. The proof places the piece, its mirror image in y = 0, and both turned upside down (z -> -z) and moved by L/2 along the column, with the lattice (L, 0, 0), (0, sqrt 3, 0), (0, sqrt 3/2, 3/2): four copies per period. That the piece has a quarter of the volume of the hexagonal prism of length L follows from this count; it is not a Lean statement, and neither are its faces, edges and formula.",
 'goldberg8XXVIII_fillsSpace': "8-XXVIII: the halves of the symmetric pentagonal prism of every height H > 0 by the planes z - H/2 = k (y - x - 5/8) through its 2-fold axis, every k: every plane through the axis except the one along the lateral edges (the mirror plane of the prism; its halves are prisms over quadrilaterals, with six faces).",
}
def note(n):
    if n in NOTE: return NOTE[n]
    if n.endswith('_faces'):
        k = n.replace('_faces', '').replace('goldberg', '')
        extra = ' for every stretch lam > 0' if k == '8V' else (' for every invertible linear image' if k == '8VI0_image' else '')
        k = k.replace('_image', '')
        m = re.match(r'(\d)([IVX]+)(\d?)', k)
        name = f'{m.group(1)}-{m.group(2)}' + (f'-{m.group(3)}' if m.group(3) else '')
        return f'{name}{extra}: corners, face planes and every incidence; eight faces, the number of edges (pairs of faces sharing two corners), Euler, and Goldberg\'s face-vertex formula.'
    s = n.replace('_fillsSpace', '').replace('goldberg', '')
    m = re.match(r'(\d)([IVX]+)(\d?)', s)
    name = f'{m.group(1)}-{m.group(2)}' + (f'-{m.group(3)}' if m.group(3) else '')
    if name == '8-XXVII': return '8-XXVII, read as one sixth of 14-I (the truncated octahedron), as the second clause of the caption gives it (one member: no free parameter). Goldberg\'s figure shows the other reading, the sixth of the hexagonal prism in the caption\'s first clause: for 0 < f < 1/3 a solid with the same face counts, not congruent to this one; it is `goldberg8XXVIIhex_fillsSpace`.'
    return f'{name}, as rebuilt (one member: the construction has no free parameter in the paper).'
def srcof(n):
    lab = note(n).split(':')[0].split(',')[0]
    if ' for every' in lab: lab = lab.split(' for every')[0] + ' for every member'
    if 'unequal caps' in note(n).split(':')[0] and 'fam' in n: lab = '8-IX with unequal caps for every member'
    if n == 'goldbergCut_faces': return 'Part IV Theorem 1 (edges and face-vertex formula), the twenty pieces given as cuts of a cell'
    if n == 'goldbergFam_faces': return 'Part IV Theorem 1 (edges and face-vertex formula), for every member of the families whose kinds of face do not change (beyond the paper, which checks stated members)'
    if n.endswith('_faces'): return 'Part IV Theorem 1 (edges and face-vertex formula), ' + lab.split(' for every')[0]
    return 'Part IV Theorem 1, ' + lab
names = ', '.join(short)
NOT = "the inclined prisms over the third hexagon family (only the maps diag(a, a, c) and the turns about the axis commute with a turn by a third, so a shear of the tiling of a right prism turns its motions into maps that are not isometries, and the section across the lateral edges is in general not a hexagon of the same family: no tiling is known to us), and over the second family when the prism leans neither along nor across the glide axis (the same holds for its glide reflections); the halves of inclined prisms other than 8-IV; 8-XXX for the depths z9 other than -3/4 (the two-parameter family of the drawing: exact checks in Python, Section 4.11 of the paper) and 8-XXXVI (not found; Section 6 of the paper); the faces of the pieces cut by a free plane (8-I-s, 8-II-s, 8-III-s and their -0 forms, 8-IV, 8-VII-1 to 8-VII-3, 8-XXVIII, 8-XXIX): the corner list and the kinds of the faces change with the plane, so such a family has no one face-vertex formula; the paper's numbers for them are exact computations at the stated members (Section 4), not Lean; the faces, edges and formula of 8-XXX (twelve corners, 18 edges, 3113-(12)) and that it has a quarter of the volume of the hexagonal prism (exact Python checks, Section 4.11 of the paper), and the faces of the members of 8-XXVII-0 off the curve h (2 - 3f) = H (every other symbol has its faces in `goldbergFam_faces`, `goldbergCut_faces` or a `_faces` theorem); the Federico numbers (symmetry and spanning trees of the edge graph: exact Python checks, not Lean); that the normal forms are complete (every hexagon of the first family is an affine image of the gabled square; every hexagon of the second family is congruent to a `hex2Pts` and every one of the third similar to a `hex3Pts`; the positions a line of symmetry can take): short arguments by hand, given with the theorems, not Lean statements; whether Goldberg's list is complete (open); the identification of each rebuilt solid with Goldberg's drawing (Table 1 and Section 4 of the paper give the reading)."
y = f'''# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
# formalization.yaml v0.4
version: "v0.4"

project:
  name: "Goldberg's space-filling octahedra: every rebuilt symbol of his 1981 table fills space"
  description: >-
    Michael Goldberg's table of the known convex space-filling octahedra
    (1981) lists fifty-one symbols, 8-I to 8-XXXVI with their variants.
    Fifty are rebuilt exactly, forty-nine from his text and 8-XXX from
    his drawing; for each the rebuilt solid fills
    Euclidean 3-space in the strict sense of Parts I to III: it is a compact
    convex body with non-empty interior, and countably many isometric copies
    cover space, have pairwise disjoint interiors and are locally finite.
    Every symbol whose construction has free parameters is proved for every
    member in the hypotheses of its theorem: 8-I for right and inclined
    prisms, 8-II for right prisms and for those leaning along or across
    the glide axis, 8-III for right prisms, 8-XXX for every length at the
    one depth read from the drawing; the symbols without a free parameter
    are proved as rebuilt. The definitions of DICTO's Part I to Part III
    entries are carried over word for word, and their library with the
    differences listed in the README (import lines, two lemma names, eight
    certificate checks not split into parts). This formalises Theorem 1 of DICTO's
    Part IV paper (paper #139, Version 2, 28 December 2026, DICTO DOI
    10.5281/zenodo.25718998) with the exceptions listed under sources;
    8-XXXVI is open.
  authors:
    - "DICTO"
  license: "Apache-2.0"
  responsible_maintainers:
    - "DICTO"

classification:
  arxiv: ["math.MG"]
  msc2020: ["52C22", "52B10"]

sources:
  - title: "Goldberg's Space-Fillers Revisited: Knowns and Unknowns. Part IV: The Octahedra (paper #139, Version 2, 28 December 2026; Theorem 1)"
    authors:
      - "DICTO"
    id: "doi:10.5281/zenodo.25718998"
    type: "paper"
    location: "https://doi.org/10.5281/zenodo.25718998 (all versions: https://doi.org/10.5281/zenodo.25677901)"
    relationship: "formalizes"
    note: >-
      Theorem 1 for the fifty rebuilt symbols, as stated in the
      theorems below. Not formalised: {NOT}
    license: "CC-BY-SA-4.0"
    author_endorsement: "participated"
  - title: "On the space-filling octahedra"
    authors:
      - "M. Goldberg"
    type: "paper"
    location: "Geom. Dedicata 10 (1981) 323-335"
    relationship: "formalizes"
    note: >-
      Goldberg's table of the space-filling octahedra and his constructions,
      from which he concludes that each piece fills space. They supply the
      pieces and the route of each proof. His Federico numbers, edge counts
      and face-vertex formulas are not formalised.
    author_endorsement: "n/a"
  - title: "On paving the plane"
    authors:
      - "R. B. Kershner"
    id: "doi:10.1080/00029890.1968.11971075"
    type: "paper"
    location: "Amer. Math. Monthly 75 (1968) 839-844"
    relationship: "background"
    note: "The three hexagon families of 8-I to 8-III (they go back to Reinhardt, 1918)."
    author_endorsement: "n/a"
  - title: "Goldberg's Space-Fillers Revisited: Knowns and Unknowns. Part III: The Heptahedra (paper #135)"
    authors:
      - "DICTO"
    id: "doi:10.5281/zenodo.25306905"
    type: "paper"
    location: "https://doi.org/10.5281/zenodo.25306905"
    relationship: "background"
    note: "Part III and its library (with Parts I and II), used here with the differences listed in the README (import lines, two lemma names, eight certificate checks not split into parts); several parents of the octahedra are Part III pieces."
    license: "CC-BY-SA-4.0"
    author_endorsement: "participated"

related_formalizations:
  - id: "PALOMAR-2026-12-06-000062"
    relationship: "other"
    note: "DICTO's Part I entry (goldberg-revisited-lean). Shared: the definitions Space, IsTiling, FillsSpace and the Part I and II definitions, carried unchanged in the same definitions block. New here: the definitions of the namespace Octahedra and all {len(short)} theorems; no theorem of that entry is restated."
  - id: "PALOMAR-2026-12-12-000015"
    relationship: "other"
    note: "DICTO's Part II entry (goldberg-revisited-part2-lean). Shared: the Part II definitions of the same definitions block and the library. New here: the namespace Octahedra and all {len(short)} theorems; no theorem of that entry is restated."
  - id: "PALOMAR-2026-12-19-000331"
    relationship: "other"
    note: "DICTO's Part III entry (goldberg-revisited-part3-lean). Shared: the library (carried over with the differences listed in the README), with the Part III parents (the pinwheel pieces, the capped prisms, the pentagonal and hexagonal prisms) from which several octahedra are cut. New here: the namespace Octahedra and all {len(short)} theorems; no theorem of that entry is restated."

status:
  scope: >-
    Formalised: FillsSpace for every rebuilt symbol of Goldberg's 1981
    table, and the face data of the `_faces` theorems, as stated ({names}; namespace GoldbergRevisited.Octahedra).
    Not formalised: {NOT}
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: []

automation:
  methods:
    - method: "agent"
      models: ["Claude Opus (Anthropic)"]
      framework: "Claude Code (Opus)"
      tool_setup: >-
        A Claude Code agent wrote the Lean statements and proofs in a terminal
        session, compiling with Lake against Mathlib v4.35.0-rc2 on a Linux
        workstation; tiling certificates generated by Python scripts from
        the exact study data and checked in Lean; plain Mathlib tactics
        otherwise.
      cost:
        wall_time: "17-26 December 2026"
        spend_usd: "subscription-based"
        hardware: "local Linux workstation"
      prompting_notes: >-
        DICTO set the project, the strict definition of filling space and the
        aim of proving every family for every member; the agent followed
        Goldberg's constructions symbol by symbol, with milestone builds and
        negative controls.
  spend_usd: "subscription-based"
  notes: >-
    DICTO directed the work; the Lean statements and proofs were written by
    the agent. Every milestone was checked by a Lake build and by #print
    axioms (only propext, Classical.choice and Quot.sound). No independent
    human line-by-line audit of the Lean code has been made.

fidelity:
  divergences: >-
    (1) Each symbol is given by explicit corners (or cutting planes), as one
    realization of its family or as a parameterized family; different
    parameter values can give similar pieces. (2) The one-member theorems
    for 8-I, 8-II, 8-III, 8-XXII, 8-XXIII and their -1 forms are kept for
    the face data; every member of these families is covered by the fam
    theorems (8-III as right prisms; 8-II as right prisms and as
    prisms leaning along or across the glide axis). The _image theorems carry a
    tiling by the linear maps that commute with its motions. (3) 13-III,
    8-III, 8-III-s, 8-XIV, 8-XXII, 8-XXIII and their -1 forms are given in
    the triangular frame (u, v, z) -> (u + v/2, sqrt 3/2 v, z). (4) FillsSpace
    allows any isometries, reflections included. (5) Some theorems hold on
    a larger set than the octahedral members (every cutting plane through
    an axis); the extra members are other convex solids. (6) 8-VI is stated
    for every invertible linear image of the gabled cell (every gabled
    parallelepiped), a larger family than the paper's gabled rhombohedra.
    (7) The hexagons of the second and third families are given in a normal
    form (hex2Pts, hex3Pts) with the hypothesis ConvexPos6 (strictly convex,
    counter-clockwise); the paper states the families by angles and sides.
    (8) 8-I-s is stated for the hexagons of the first family with a line of
    symmetry, in the two positions the line can take; the centrally
    symmetric ones are 8-IV. (9) 8-XXX is rebuilt from Goldberg's drawing
    (his text gives no construction) and is stated at the one depth
    z9 = -3/4 read from the drawing, for every length L > 0; the other
    depths of the family are not covered.

review:
  status: "self-assessed"
  reviewers:
    - "none"
  notes: >-
    The statement file was compared with the Part IV paper (Table 1). The
    paper has not had human peer review.

alignment:
  namespace: "GoldbergRevisited.Octahedra"
  statements:
'''
for n in short:
    y += f'''    - source: "{srcof(n)}"
      lean: "GoldbergRevisited.Octahedra.{n}"
      module: "Challenge"
      status: "proved"
      note: "{note(n)}"
'''
y += '''
acknowledgements: >-
  Mathlib and the Lean FRO toolchain; the Palomar template. Mathematical
  credits as listed under sources and as cited in the paper: Goldberg
  (1974, 1976, 1978, 1979, 1981, 1982); Reinhardt; Kershner; Stein; Federico.
'''
open('formalization.yaml', 'w').write(y)
c = '''# Claims and the theorems that prove them

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
`FillsSpace P` (Part I's definition, unchanged): `P` is compact and convex with non-empty interior, and countably many
isometric copies cover space, have pairwise disjoint interiors and are locally finite.

'''
faces = [n for n in short if n.endswith('_faces')]
fam = [n for n in short if n not in faces and ('fam_' in n or any(k in n for k in ('8IV_', '8V_', '8XXIX', '8VII1_', '8VII2_', '8VII3_', '8IX_', '8XXIV', '8XXV_', '8XXVI_', '8XXVII0', '8XXVIIhex', '8XXVIII', '8Is_', '8IIs_', '8IIIs_')))]
img = [n for n in short if n.endswith('_image') and n not in fam]
xxx = [n for n in short if n == 'goldberg8XXX_fillsSpace']
one = [n for n in short if n not in fam and n not in img and n not in faces and n not in xxx]
assert len(fam) + len(img) + len(one) + len(faces) + len(xxx) == len(short) == len(set(short))
c += f'- Theorem 1, the symbols whose constructions have free parameters fill space for every member in the hypotheses :: construction :: {", ".join(fam)} :: each theorem is quantified over all parameters of its construction (goldberg8IIs_fillsSpace and goldberg8IIIs_fillsSpace over every plane through the 2-fold axis of one symmetric prism; goldberg8IIsfam_fillsSpace and goldberg8IIIsfam_image over every symmetric member as well)\n'
c += f'- Theorem 1, every other rebuilt symbol fills space (one member each, as rebuilt) :: construction :: {", ".join(one)} :: the paper rebuilds these as single solids; the statement is the rebuilt solid itself (for 8-I, 8-II, 8-III, 8-VI-0, 8-VIII, 8-XX to 8-XXIII and their -1 forms, 13-III and 8-XIV the one member is kept beside the theorem for every member)\n'
c += "- Theorem 1, 8-XXX (rebuilt from Goldberg's drawing, member z9 = -3/4) fills space for every length of the column :: construction :: goldberg8XXX_fillsSpace :: quantified over every length L > 0; the piece is the convex hull of the twelve corners read from the drawing at z9 = -3/4, and only that member is claimed\n"
c += f'- Section 4, the linear images that keep the tiling of a one-member symbol fill space :: construction :: {", ".join(img)} :: quantified over every invertible map of the stated form\n'
c += f'- Section 4, faces, edges, Euler\'s relation and Goldberg\'s face-vertex formula of the fourteen pieces given by their corners and the twenty pieces given as cuts of a cell, and of every member of the twenty-one families whose kinds of face do not change :: structure :: {", ".join(faces)} :: FaceData states the hull, the face planes, every incidence, the edge count as pairs of planes sharing two corners, and the two lists; one member each except 8-V (every lam > 0) and 8-VI-0 (every invertible linear image); goldbergCut_faces is one statement over the list of the twenty cut pieces, each with its own numbers; goldbergFam_faces is one conjunction, each part quantified over all parameters in its hypotheses and over every invertible linear map\n\n'
c += 'Not formalised (one list, the same in README and formalization.yaml): ' + NOT + '\n'
open('CLAIMS.md', 'w').write(c)
r = f'''# Goldberg's Space-Filling Octahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1 of DICTO's Part IV paper**, *Goldberg's Space-Fillers Revisited: Knowns
and Unknowns. Part IV: The Octahedra* (paper #139, Version 2, 28 December 2026, DICTO DOI: 10.5281/zenodo.25718998; all versions: 10.5281/zenodo.25677901), for the fifty rebuilt symbols.

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling octahedra in *On
the space-filling octahedra* (Geom. Dedicata 10 (1981) 323–335): fifty-one symbols, 8-I to 8-XXXVI with their variants,
each a prism over a plane-filling hexagon (Reinhardt, Kershner) or a slice, half, third, quarter or sixth of a solid that
fills space. New: a machine-checked proof that **every rebuilt symbol fills space**, under the strict definition of
Parts I to III (compact convex body with non-empty interior, countably many isometric copies, cover, pairwise disjoint
interiors, locally finite). Question answered: does every octahedron of Goldberg's table that can be rebuilt fill
space? Yes, for the fifty rebuilt symbols, as stated; 8-XXXVI is open (not found).

This entry extends DICTO's Part I to Part III entries. Their definitions are carried over word for word: the Part I and
II definitions open the definitions block of `Challenge.lean`, the Part IV definitions follow in the namespace
`GoldbergRevisited.Octahedra` (the same text stands in `GoldbergRevisited/Statement.lean`, right after the Part I and II
block; `GoldbergRevisited/Statement4.lean` re-exports it); the Part III definitions (namespace `Heptahedra`) stand in
`GoldbergRevisited/Statement.lean` only. The Part I and II block also holds the definitions of the pentahedra and
hexahedra of those entries, which no statement here uses; they are carried unchanged. Their library is carried over; against the registered Part III
entry (commit d1b0552) the differences are these: 158 of its 171 modules are equal or differ only in import lines (the
lane imports of `scripts/chain_all.py` only order the build); `Statement.lean` has the Part IV definitions inserted and no
line removed; two lemmas have other names here, `fillsSpace_half` and `tet_sub` for Part III's `fillsSpace_half_pair`
and `tet_sub_cube` (six modules); and eight certificates in six modules (`Hepta7XXI`, `Hepta7XXIII`, `Hepta7XXXII`,
`Hepta7XXXIV`, `Penta5VI0`, `Penta5VII`) are checked by one `decide +kernel` each instead of Part III's check split into
parts, so the part theorems of that split are not here.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

{len(short)} theorems in `Challenge.lean` (statements, `sorry`) and `Solution.lean` (proofs from the library):

''' + '\n'.join(f'- `{n}`: {note(n)}' for n in short) + f'''

Not formalised: {NOT}

## Checking

`lake build` builds the library, `Challenge` and `Solution`; `python3 scripts/compare_statements.py Challenge.lean
Solution.lean .` checks that the statements and definitions agree word for word; `scripts/verify-comparator.sh` runs
the comparator. Axioms: only `propext`, `Classical.choice`, `Quot.sound`.

No independent human line-by-line audit of the Lean code has been made; the paper has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Credits

Goldberg (1974, 1976, 1978, 1979, 1981, 1982) for the pieces and constructions; Reinhardt and Kershner for the hexagon families;
Stein and Federico as cited in the paper. Mathlib and the Lean FRO toolchain.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
'''
open('README.md', 'w').write(r)
print('formalization.yaml, CLAIMS.md, README.md written;', len(short), 'theorems')
