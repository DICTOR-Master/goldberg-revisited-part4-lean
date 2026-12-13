# Goldberg's Space-Filling Heptahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1 of DICTO's paper #135**, *Goldberg's Space-Fillers Revisited: Knowns
and Unknowns. Part III: The Heptahedra* (Version 1, 13 December 2026,
DICTO DOI: [10.5281/zenodo.25150972](https://doi.org/10.5281/zenodo.25150972); all versions [10.5281/zenodo.25150971](https://doi.org/10.5281/zenodo.25150971)).

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling heptahedra in
*On the space-filling heptahedra* (Geom. Dedicata 7 (1978) 175–184): fifty-six symbols in thirty-five classes, 7-I to
7-XXXV, most of them infinite families, with constructions in the text for all but the pentagonal prisms 7-I to 7-IX,
which he bases on the plane-filling pentagons of Kershner and of James. New: a machine-checked proof that **every member
of every one of the fifty-six families fills space** (the pentagonal prisms 7-II to 7-IX as right prisms; 7-I right or
inclined; inclined 7-II leaning along or across the glide axis of its tiling), under the strict definition of filling
space of Parts I and II (compact convex body with non-empty interior, countably many isometric copies, cover, pairwise
disjoint interiors, locally finite). The prisms over the pentagons of types 2 and 6 to 9, whose tilings are not
tile-transitive and in two cases not edge-to-edge, are proved by a covering argument from local charts; James's tiling of
his pentagon (7-IX) is made exact in one parameter over the whole family. We found no earlier machine-checked proof that
Goldberg's heptahedra fill space (sources in the paper, Section 7). Question answered: does every heptahedron of
Goldberg's table fill space, for every member of its family? Yes, with the prisms as stated above.

This entry extends DICTO's Part I entry ([goldberg-revisited-lean](https://github.com/DICTOR-Master/goldberg-revisited-lean),
paper #129, registered on Palomar as PALOMAR-2026-12-06-000062) and the Part II library (paper #134): their definitions
and library are carried over unchanged, and the Part III definitions follow them in the same definitions block.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

`Challenge.lean` states 54 theorems in the namespace `GoldbergRevisited.Heptahedra`; `Solution.lean` proves them. Each
heptahedron is defined as the convex hull of the corners of its construction (or the part of a parent solid cut off by
planes), in free parameters, and `FillsSpace P` is Part I's predicate, unchanged:
`∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g`.

## Correspondence with the paper

| Lean theorem (`GoldbergRevisited.Heptahedra.`) | Goldberg symbol(s) |
|---|---|
| `goldberg7I_fillsSpace` | 7-I, right or inclined prism over every type-1 pentagon |
| `goldberg7Is_fillsSpace` | 7-I-s (half of a symmetric type-1 prism through its 2-fold axis) |
| `goldberg7II_fillsSpace` | 7-II, right prisms over type-2 pentagons in the normal form of Section 4 |
| `goldberg7IIs_fillsSpace` | 7-II-s, and 7-II-s-0 at the slopes through two corners |
| `goldberg7IIi_along` | inclined 7-II, lateral edges leaning along the glide axis |
| `goldberg7IIi_across` | inclined 7-II, lateral edges leaning across the glide axis |
| `goldberg7III_fillsSpace` | 7-III in normal position |
| `t3C_fillsSpace` | 7-III in every position and size (rotation-dilation) |
| `goldberg7IIIs_fillsSpace` | 7-III-s, and 7-III-s-0 at m = ±2h/3, ±h |
| `goldberg7IV_fillsSpace` | 7-IV in normal position |
| `t4C_fillsSpace` | 7-IV in every position and size (rotation-dilation) |
| `goldberg7IVs_fillsSpace` | 7-IV-s |
| `goldberg7V_fillsSpace` | 7-V |
| `goldberg7VI_fillsSpace` | 7-VI (normal form, Section 4) |
| `goldberg7VII_fillsSpace` | 7-VII (normal form, Section 4) |
| `goldberg7VIII_fillsSpace` | 7-VIII (normal form, Section 4) |
| `goldberg7IX_fillsSpace` | 7-IX, prisms over James's pentagon, w = tan(D/4) over the whole family |
| `goldberg7IXs_fillsSpace` | 7-IX-s, and 7-IX-s-0 at m = ±H/2, ±H |
| `goldberg7X_fillsSpace` | 7-X |
| `goldberg7X0_fillsSpace` | 7-X-0 (our reconstruction) |
| `goldberg7XI_fillsSpace` | 7-XI |
| `goldberg7XII_fillsSpace` | 7-XII (0 < t < b) and 7-XII-0 (t = b) |
| `goldberg7XIII_fillsSpace` | 7-XIII |
| `goldberg7XIII0_fillsSpace` | 7-XIII-0 |
| `goldberg7XIV_fillsSpace` | 7-XIV |
| `goldberg7XIV0_fillsSpace` | 7-XIV-0 |
| `goldberg7XV_fillsSpace` | 7-XV (L > 0) and 7-XV-0 (L = 0), our reconstructions |
| `goldberg7XVI_fillsSpace` | 7-XVI |
| `goldberg7XVII_fillsSpace` | 7-XVII |
| `goldberg7XVIII_fillsSpace` | 7-XVIII (quarter of the 1981 cell, as read in Section 5) |
| `goldberg7XVIII0_fillsSpace` | 7-XVIII-0 |
| `goldberg7XIX_fillsSpace` | 7-XIX |
| `goldberg7XX_fillsSpace` | 7-XX (L > 0) and 7-XX-0 (L = 0) |
| `goldberg7XXI_fillsSpace` | 7-XXI |
| `goldberg7XXII_fillsSpace` | 7-XXII |
| `goldberg7XXII0_fillsSpace` | 7-XXII-0 |
| `goldberg7XXIII_fillsSpace` | 7-XXIII |
| `goldberg7XXIV_fillsSpace` | 7-XXIV |
| `goldberg7XXV_fillsSpace` | 7-XXV |
| `goldberg7XXVI_fillsSpace` | 7-XXVI |
| `goldberg7XXVII_fillsSpace` | 7-XXVII |
| `goldberg7XXVII1_fillsSpace` | 7-XXVII-1 |
| `goldberg7XXVIII_fillsSpace` | 7-XXVIII |
| `goldberg7XXVIII1_fillsSpace` | 7-XXVIII-1 |
| `goldberg7XXIX_fillsSpace` | 7-XXIX |
| `goldberg7XXIX1_fillsSpace` | 7-XXIX-1 |
| `goldberg7XXX_fillsSpace` | 7-XXX |
| `goldberg7XXXI_fillsSpace` | 7-XXXI |
| `goldberg7XXXII_fillsSpace` | 7-XXXII |
| `goldberg7XXXIII_fillsSpace` | 7-XXXIII |
| `goldberg7XXXIV_fillsSpace` | 7-XXXIV |
| `goldberg7XXXIV1_fillsSpace` | 7-XXXIV-1 |
| `goldberg7XXXIV2_fillsSpace` | 7-XXXIV-2 |
| `goldberg7XXXV_fillsSpace` | 7-XXXV |

The four extra theorems (`t3C_fillsSpace`, `t4C_fillsSpace`, `goldberg7IIi_along`, `goldberg7IIi_across`) carry 7-III and
7-IV to every position and size, and prove the two inclined 7-II cases. The paper's Table 1 lists the construction and the
library module of every class; its Table 2 compares Goldberg's printed Federico numbers and edge counts with the exact pieces.

## Scope

Not formalised: the inclined prisms 7-III to 7-IX and the other leans of 7-II (left open in the paper, Section 4.8);
whether Goldberg's list is complete (open); the check of his table and text (Section 5 of the paper, by exact computation);
Dehn invariants. 7-X-0, 7-XV and 7-XV-0 are our reconstructions (the text gives no construction); 7-XVIII and 7-XVIII-0
follow our reading of the cell of Goldberg's 1981 paper. FillsSpace allows any isometries, reflections included.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The definitions block of `Challenge.lean` is a verbatim copy of `GoldbergRevisited/Statement.lean` (Parts I and II,
then the Part III definitions in namespace `Heptahedra`), in one module; `scripts/compare_statements.py` checks it. Axioms: `propext`, `Classical.choice`,
`Quot.sound` only. The three kernels (Lean, NanoDa, con-ron) accept the 54 theorems; the comparator rejects a copy of the
entry with one hypothesis changed.

The statements and proofs were written with an AI agent (Claude Code, Opus); no independent human line-by-line audit; the
paper has not had human peer review.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
