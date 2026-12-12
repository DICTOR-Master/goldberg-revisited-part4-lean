module

public import Mathlib
public import GoldbergRevisited.HeptaStatement
public import GoldbergRevisited.Basic
public import GoldbergRevisited.Hepta7I
public import GoldbergRevisited.Hepta7II
public import GoldbergRevisited.Hepta7III
public import GoldbergRevisited.Hepta7IIIC
public import GoldbergRevisited.Hepta7IIIs
public import GoldbergRevisited.Hepta7IIi
public import GoldbergRevisited.Hepta7IIs
public import GoldbergRevisited.Hepta7IV
public import GoldbergRevisited.Hepta7IX
public import GoldbergRevisited.Hepta7IXs
public import GoldbergRevisited.Hepta7Is
public import GoldbergRevisited.Hepta7V
public import GoldbergRevisited.Hepta7VI
public import GoldbergRevisited.Hepta7VII
public import GoldbergRevisited.Hepta7VIII
public import GoldbergRevisited.Hepta7VT
public import GoldbergRevisited.Hepta7X0
public import GoldbergRevisited.Hepta7XIII
public import GoldbergRevisited.Hepta7XIIIT
public import GoldbergRevisited.Hepta7XIV
public import GoldbergRevisited.Hepta7XIV0
public import GoldbergRevisited.Hepta7XIX
public import GoldbergRevisited.Hepta7XV
public import GoldbergRevisited.Hepta7XVI
public import GoldbergRevisited.Hepta7XVIII
public import GoldbergRevisited.Hepta7XVIIIQ
public import GoldbergRevisited.Hepta7XVIIIT
public import GoldbergRevisited.Hepta7XXI
public import GoldbergRevisited.Hepta7XXII
public import GoldbergRevisited.Hepta7XXIII
public import GoldbergRevisited.Hepta7XXIX
public import GoldbergRevisited.Hepta7XXVII
public import GoldbergRevisited.Hepta7XXVIII
public import GoldbergRevisited.Hepta7XXX
public import GoldbergRevisited.Hepta7XXXII
public import GoldbergRevisited.Hepta7XXXIV
public import GoldbergRevisited.HeptaCell
public import GoldbergRevisited.HeptaHalf
public import GoldbergRevisited.HeptaHex
public import GoldbergRevisited.HexaHouse
public import GoldbergRevisited.HexaQuad
public import GoldbergRevisited.PoincareCover
public import GoldbergRevisited.PrismLift
public import GoldbergRevisited.PrismVolume

@[expose] public section

/-!
# Goldberg Revisited, Part III: Goldberg's space-filling heptahedra fill space, every member of each family (proved)

**What "fills space" means here** (as in Parts I and II). `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of
isometries of Euclidean 3-space) says: `P` is a convex body (compact, convex, with non-empty interior); the index type
is countable; the copies `g i '' P` cover space; they have pairwise disjoint interiors; and they are locally finite.
`FillsSpace P` says that some such family exists.

**The pieces.** M. Goldberg, "On the space-filling heptahedra", Geom. Dedicata 7 (1978) 175–184 (table pp. 176–180),
fifty-six symbols in thirty-five classes, 7-I to 7-XXXV. Each piece is the convex hull of its corners, or the part of a
parent solid cut off by planes, rebuilt from Goldberg's constructions, each family with its free parameters
(definitions in the namespace `GoldbergRevisited.Heptahedra` below). The pentagonal prisms 7-I to 7-IX are stated for
right prisms over every convex pentagon of the type in a normal form (7-I also inclined, 7-II also inclined along or
across the glide axis of its tiling, types 3 and 4 also in every position and size); the forms with suffix -0, -1, -2
and -s-0 are members of the family theorems. 7-X-0, 7-XV and 7-XV-0 are reconstructions (the text gives no
construction for them). The definitions block begins with the Part I and Part II definitions, unchanged, because the
Part III statements use `Space`, `FillsSpace` and helpers from them.
-/

namespace GoldbergRevisited

open Set

namespace Heptahedra

theorem goldberg7I_fillsSpace {f₁ f₂ f₃ E : Space} (o : Space) {s : ℝ} (h12 : 0 < rdet f₁ f₂ E) (h13 : 0 ≤ rdet f₁ f₃ E) (h23 : 0 ≤ rdet f₂ f₃ E) (h33 : 0 < rdet f₁ f₃ E + rdet f₂ f₃ E) (hs : |s| ≤ 1 / 2) (hcop : rdet f₁ f₂ f₃ = 0) : FillsSpace (goldberg7I f₁ f₂ f₃ E o s) := by
  apply _root_.GoldbergRevisited.goldberg7I_fillsSpace <;> assumption

theorem goldberg7Is_fillsSpace {a p q r dx L : ℝ} (ha : 0 < a) (hap : a < p) (hq : 0 < q) (hr : (p - a) * r = q * (2 * p - a)) (hL : 0 < L) (m : ℝ) : FillsSpace (goldberg7Is a p q r dx L m) := by
  apply _root_.GoldbergRevisited.goldberg7Is_fillsSpace <;> assumption

theorem goldberg7II_fillsSpace {a2 b1 b2 l H : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hH : 0 < H) (hc : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l)) : FillsSpace (goldberg7II a2 b1 b2 l H) := by
  apply _root_.GoldbergRevisited.goldberg7II_fillsSpace <;> assumption

theorem goldberg7IIs_fillsSpace {H : ℝ} (hH : 0 < H) (k : ℝ) : FillsSpace (goldberg7IIs H k) := by
  apply _root_.GoldbergRevisited.goldberg7IIs_fillsSpace <;> assumption

theorem goldberg7IIi_along {a2 b1 b2 l H : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hH : 0 < H) (hc : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l)) (κ : ℝ) : FillsSpace (goldberg7IIi a2 b1 b2 l H κ 0) := by
  apply _root_.GoldbergRevisited.goldberg7IIi_along <;> assumption

theorem goldberg7IIi_across {a2 b1 b2 l H : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hH : 0 < H) (hc : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l)) (κ : ℝ) : FillsSpace (goldberg7IIi a2 b1 b2 l H 0 κ) := by
  apply _root_.GoldbergRevisited.goldberg7IIi_across <;> assumption

theorem goldberg7III_fillsSpace {e h : ℝ} (he0 : 0 < e) (he1 : 0 < 1 - e) (hh : 0 < h) : FillsSpace (goldberg7III e h) := by
  apply _root_.GoldbergRevisited.goldberg7III_fillsSpace <;> assumption

theorem t3C_fillsSpace {e h c1 c2 : ℝ} (hc : c1 ≠ 0 ∨ c2 ≠ 0) (he0 : 0 < e) (he1 : 0 < 1 - e) (hh : 0 < h) : FillsSpace ((convexHull ℝ) (t3CPts e h c1 c2)) := by
  apply _root_.GoldbergRevisited.t3C_fillsSpace <;> assumption

theorem goldberg7IIIs_fillsSpace {h : ℝ} (hh : 0 < h) (m : ℝ) : FillsSpace (goldberg7IIIs h m) := by
  apply _root_.GoldbergRevisited.goldberg7IIIs_fillsSpace <;> assumption

theorem goldberg7IV_fillsSpace {b1 b2 h : ℝ} (hb2 : 0 ≤ -b2) (hb12 : 0 < b1 + b2) (hb3 : 0 < 1 - b1 + b2) (hh : 0 < h) : FillsSpace (goldberg7IV b1 b2 h) := by
  apply _root_.GoldbergRevisited.goldberg7IV_fillsSpace <;> assumption

theorem t4C_fillsSpace {b1 b2 h c1 c2 : ℝ} (hc : c1 ≠ 0 ∨ c2 ≠ 0) (hb2 : 0 ≤ -b2) (hb12 : 0 < b1 + b2) (hb3 : 0 < 1 - b1 + b2) (hh : 0 < h) : FillsSpace ((convexHull ℝ) (t4CPts b1 b2 h c1 c2)) := by
  apply _root_.GoldbergRevisited.t4C_fillsSpace <;> assumption

theorem goldberg7IVs_fillsSpace {b2 h : ℝ} (hb2 : 0 ≤ -b2) (hb : 0 < 1 / 2 + b2) (hh : 0 < h) (m : ℝ) : FillsSpace (goldberg7IVs b2 h m) := by
  apply _root_.GoldbergRevisited.goldberg7IVs_fillsSpace <;> assumption

theorem goldberg7V_fillsSpace {c1 c2 h : ℝ} (hB : 0 < sq3 * c1 + c2) (hE : 0 < -(sq3 * c1 + 3 * c2)) (hD : 0 < sq3 * (c1 ^ 2 - c1 + c2 ^ 2) + c2) (hh : 0 < h) : FillsSpace (goldberg7V c1 c2 h) := by
  apply _root_.GoldbergRevisited.goldberg7V_fillsSpace <;> assumption

theorem goldberg7VI_fillsSpace {t H : ℝ} (hH : 0 < H) (hc : ConvexPos5 (t6A t) (t6B t) (t6C t) (t6D t) (t6E t)) : FillsSpace (goldberg7VI t H) := by
  apply _root_.GoldbergRevisited.goldberg7VI_fillsSpace <;> assumption

theorem goldberg7VII_fillsSpace {t H : ℝ} (hH : 0 < H) (hc : ConvexPos5 (t7A t) (t7B t) (t7C t) (t7D t) (t7E t)) : FillsSpace (goldberg7VII t H) := by
  apply _root_.GoldbergRevisited.goldberg7VII_fillsSpace <;> assumption

theorem goldberg7VIII_fillsSpace {t H : ℝ} (hH : 0 < H) (hc : ConvexPos5 (t8A t) (t8B t) (t8C t) (t8D t) (t8E t)) : FillsSpace (goldberg7VIII t H) := by
  apply _root_.GoldbergRevisited.goldberg7VIII_fillsSpace <;> assumption

theorem goldberg7IX_fillsSpace {w H : ℝ} (hH : 0 < H) (hw1 : 0 < w ^ 2 + 4 * w - 1) (hw2 : 0 < 1 - w - w ^ 2) (hc : ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w)) : FillsSpace (goldberg7IX w H) := by
  apply _root_.GoldbergRevisited.goldberg7IX_fillsSpace <;> assumption

theorem goldberg7IXs_fillsSpace {H : ℝ} (hH : 0 < H) (m : ℝ) : FillsSpace (goldberg7IXs H m) := by
  apply _root_.GoldbergRevisited.goldberg7IXs_fillsSpace <;> assumption

theorem goldberg7X_fillsSpace {w b c L : ℝ} (dx : ℝ) (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (m : ℝ) : FillsSpace (goldberg7X w b c L dx m) := by
  apply _root_.GoldbergRevisited.goldberg7X_fillsSpace <;> assumption

theorem goldberg7X0_fillsSpace (s t u : ℝ) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) : FillsSpace (goldberg7X0 s t u) := by
  apply _root_.GoldbergRevisited.goldberg7X0_fillsSpace <;> assumption

theorem goldberg7XI_fillsSpace {w b c L : ℝ} (dx : ℝ) (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) : FillsSpace (goldberg7XI w b c L dx) := by
  apply _root_.GoldbergRevisited.goldberg7XI_fillsSpace <;> assumption

theorem goldberg7XII_fillsSpace {w b c L : ℝ} (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (t : ℝ) : FillsSpace (goldberg7XII w b c L t) := by
  apply _root_.GoldbergRevisited.goldberg7XII_fillsSpace <;> assumption

theorem goldberg7XIII_fillsSpace {H u t : ℝ} (hu : 0 < u) (ht : 0 < t) (huH : u ≤ H) (htH : t ≤ H) : FillsSpace (goldberg7XIII H u t) := by
  apply _root_.GoldbergRevisited.goldberg7XIII_fillsSpace <;> assumption

theorem goldberg7XIII0_fillsSpace {H u : ℝ} (hu : 0 < u) (huH : u ≤ H) : FillsSpace (goldberg7XIII0 H u) := by
  apply _root_.GoldbergRevisited.goldberg7XIII0_fillsSpace <;> assumption

theorem goldberg7XIV_fillsSpace {g : ℝ} (hg : 0 ≤ g) : FillsSpace (goldberg7XIV g) := by
  apply _root_.GoldbergRevisited.goldberg7XIV_fillsSpace <;> assumption

theorem goldberg7XIV0_fillsSpace : FillsSpace goldberg7XIV0 := by
  apply _root_.GoldbergRevisited.goldberg7XIV0_fillsSpace <;> assumption

theorem goldberg7XV_fillsSpace {A B h L : ℝ} (hA : 0 < A) (hB : 0 < B) (hh : 0 < h) (hL : 0 ≤ L) : FillsSpace (goldberg7XV A B h L) := by
  apply _root_.GoldbergRevisited.goldberg7XV_fillsSpace <;> assumption

theorem goldberg7XVI_fillsSpace (o a b e n : Space) (h : rdet a b e ≠ 0) (hn : n ≠ 0) : FillsSpace (goldberg7XVI o a b e n) := by
  apply _root_.GoldbergRevisited.goldberg7XVI_fillsSpace <;> assumption

theorem goldberg7XVII_fillsSpace (o a b e : Space) (h : rdet a b e ≠ 0) : FillsSpace (goldberg7XVI o a b e (a + b + e)) := by
  apply _root_.GoldbergRevisited.goldberg7XVII_fillsSpace <;> assumption

theorem goldberg7XVIII_fillsSpace {p q H a u : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hH : 0 ≤ H) (hu : 0 < u) (hua : u < a) : FillsSpace (goldberg7XVIII p q H a u) := by
  apply _root_.GoldbergRevisited.goldberg7XVIII_fillsSpace <;> assumption

theorem goldberg7XVIII0_fillsSpace {p q a u : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hu : 0 < u) (hua : u < a) : FillsSpace (goldberg7XVIII0 p q a u) := by
  apply _root_.GoldbergRevisited.goldberg7XVIII0_fillsSpace <;> assumption

theorem goldberg7XIX_fillsSpace {a g₁ g₂ : ℝ} (ha : 0 < a) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) : FillsSpace (goldberg7XIX a g₁ g₂) := by
  apply _root_.GoldbergRevisited.goldberg7XIX_fillsSpace <;> assumption

theorem goldberg7XX_fillsSpace {a b h L : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hL : 0 ≤ L) : FillsSpace (goldberg7XX a b h L) := by
  apply _root_.GoldbergRevisited.goldberg7XX_fillsSpace <;> assumption

theorem goldberg7XXI_fillsSpace : FillsSpace goldberg7XXI := by
  apply _root_.GoldbergRevisited.goldberg7XXI_fillsSpace <;> assumption

theorem goldberg7XXII_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXII t) := by
  apply _root_.GoldbergRevisited.goldberg7XXII_fillsSpace <;> assumption

theorem goldberg7XXII0_fillsSpace : FillsSpace goldberg7XXII0 := by
  apply _root_.GoldbergRevisited.goldberg7XXII0_fillsSpace <;> assumption

theorem goldberg7XXIII_fillsSpace : FillsSpace goldberg7XXIII := by
  apply _root_.GoldbergRevisited.goldberg7XXIII_fillsSpace <;> assumption

theorem goldberg7XXIV_fillsSpace : FillsSpace goldberg7XXIV := by
  apply _root_.GoldbergRevisited.goldberg7XXIV_fillsSpace <;> assumption

theorem goldberg7XXV_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXV t) := by
  apply _root_.GoldbergRevisited.goldberg7XXV_fillsSpace <;> assumption

theorem goldberg7XXVI_fillsSpace {g : ℝ} (hg : 0 ≤ g) (t : ℝ) : FillsSpace (goldberg7XXVI g t) := by
  apply _root_.GoldbergRevisited.goldberg7XXVI_fillsSpace <;> assumption

theorem goldberg7XXVII_fillsSpace {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXVII f H) := by
  apply _root_.GoldbergRevisited.goldberg7XXVII_fillsSpace <;> assumption

theorem goldberg7XXVII1_fillsSpace {f g : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXVII1 f g H) := by
  apply _root_.GoldbergRevisited.goldberg7XXVII1_fillsSpace <;> assumption

theorem goldberg7XXVIII_fillsSpace {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXVIII f H) := by
  apply _root_.GoldbergRevisited.goldberg7XXVIII_fillsSpace <;> assumption

theorem goldberg7XXVIII1_fillsSpace {f g : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXVIII1 f g H) := by
  apply _root_.GoldbergRevisited.goldberg7XXVIII1_fillsSpace <;> assumption

theorem goldberg7XXIX_fillsSpace {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXIX f H) := by
  apply _root_.GoldbergRevisited.goldberg7XXIX_fillsSpace <;> assumption

theorem goldberg7XXIX1_fillsSpace {f g : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXIX1 f g H) := by
  apply _root_.GoldbergRevisited.goldberg7XXIX1_fillsSpace <;> assumption

theorem goldberg7XXX_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (goldberg7XXX a) := by
  apply _root_.GoldbergRevisited.goldberg7XXX_fillsSpace <;> assumption

theorem goldberg7XXXI_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (goldberg7XXXI a) := by
  apply _root_.GoldbergRevisited.goldberg7XXXI_fillsSpace <;> assumption

theorem goldberg7XXXII_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg7XXXII lam) := by
  apply _root_.GoldbergRevisited.goldberg7XXXII_fillsSpace <;> assumption

theorem goldberg7XXXIII_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXXIII t) := by
  apply _root_.GoldbergRevisited.goldberg7XXXIII_fillsSpace <;> assumption

theorem goldberg7XXXIV_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXXIV t) := by
  apply _root_.GoldbergRevisited.goldberg7XXXIV_fillsSpace <;> assumption

theorem goldberg7XXXIV1_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXXIV1 t) := by
  apply _root_.GoldbergRevisited.goldberg7XXXIV1_fillsSpace <;> assumption

theorem goldberg7XXXIV2_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXXIV2 t) := by
  apply _root_.GoldbergRevisited.goldberg7XXXIV2_fillsSpace <;> assumption

theorem goldberg7XXXV_fillsSpace : FillsSpace goldberg7XXXV := by
  apply _root_.GoldbergRevisited.goldberg7XXXV_fillsSpace <;> assumption

end Heptahedra

end GoldbergRevisited
