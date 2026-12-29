module

public import Mathlib
public import GoldbergRevisited.Statement4
public import GoldbergRevisited.P4Entry
public import GoldbergRevisited.P4XXX
public import GoldbergRevisited.P4FaceData
public import GoldbergRevisited.P4ColFamily
public import GoldbergRevisited.P4BeeFam
public import GoldbergRevisited.P4FusedFam
public import GoldbergRevisited.P4GableFam
public import GoldbergRevisited.P4Join21Fam
public import GoldbergRevisited.P4Join21iFam
public import GoldbergRevisited.P4Cell12aFam
public import GoldbergRevisited.P4Trap12VFam
public import GoldbergRevisited.P4Cell13Fam
public import GoldbergRevisited.P4HexGableHalf
public import GoldbergRevisited.P4HexHalfFam
public import GoldbergRevisited.P4Hex2Incl
public import GoldbergRevisited.P4Join22Fam
public import GoldbergRevisited.P4Join22iFam
public import GoldbergRevisited.P4Join23Fam
public import GoldbergRevisited.P4Join23iFam
public import GoldbergRevisited.P4CutFTod
public import GoldbergRevisited.P4CutFPencil
public import GoldbergRevisited.P4CutFBee
public import GoldbergRevisited.P4CutFC12a
public import GoldbergRevisited.P4CutFTrap
public import GoldbergRevisited.P4CutFSq
public import GoldbergRevisited.P4CutFSq2
public import GoldbergRevisited.P4CutFC13
public import GoldbergRevisited.P4CutFTOa
public import GoldbergRevisited.P4CutFTOb
public import GoldbergRevisited.P4CutFTOc
public import GoldbergRevisited.P4CutFTOd
public import GoldbergRevisited.P4CutFS16h
public import GoldbergRevisited.P4CutFS16q
public import GoldbergRevisited.P4FamFaces
public import GoldbergRevisited.P4FamCutBee
public import GoldbergRevisited.P4FamCutC12a
public import GoldbergRevisited.P4FamCutC12
public import GoldbergRevisited.P4FamCutTrap
public import GoldbergRevisited.P4FamCutC13
public import GoldbergRevisited.P4FamSlice4
public import GoldbergRevisited.P4FamSlice6
public import GoldbergRevisited.P4FamSlice3
public import GoldbergRevisited.P4FamSlice27

@[expose] public section

/-!
# Goldberg Revisited, Part IV: Goldberg's space-filling octahedra fill space (proofs)

Each theorem of `Challenge.lean`, stated word for word, proved from the library (`GoldbergRevisited/P4*.lean`). The pieces
of `Challenge.lean` are the library's pieces, unfolded; the frame `hexF`, the stretch `pcMap` and the maps `dE`, `gE`
of the library are the functions `hexMap`, `stretch111`, `diagMap`, `yzMap` of the statements
(`GoldbergRevisited/P4Entry.lean`).
-/

namespace GoldbergRevisited

open Set

namespace Octahedra

theorem goldberg8I_fillsSpace : FillsSpace goldberg8I := by
  exact _root_.GoldbergRevisited.goldberg8I_fillsSpace

theorem goldberg8II_fillsSpace : FillsSpace goldberg8II := by
  exact _root_.GoldbergRevisited.goldberg8II_fillsSpace

theorem goldberg8III_fillsSpace : FillsSpace goldberg8III := by
  have h := _root_.GoldbergRevisited.goldberg8III_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg8III, hexF_image] at h
  exact h

theorem goldberg8I1_fillsSpace : FillsSpace goldberg8I1 := by
  have h := _root_.GoldbergRevisited.goldberg8I1_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg8I1, hexF_image] at h
  exact h

theorem goldberg8I2_fillsSpace : FillsSpace goldberg8I2 := by
  have h := _root_.GoldbergRevisited.goldberg8I2_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg8I2, hexF_image] at h
  exact h

theorem goldberg8I1fam_fillsSpace (c t : ℝ) (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t < 2) : FillsSpace (goldberg8I1fam c t) := by
  exact _root_.GoldbergRevisited.goldberg8I1fam_fillsSpace c t hc ht0 ht1

theorem goldberg8I2fam_fillsSpace (c t : ℝ) (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t < 8 / 3) : FillsSpace (goldberg8I2fam c t) := by
  exact _root_.GoldbergRevisited.goldberg8I2fam_fillsSpace c t hc ht0 ht1

theorem goldberg8XXII_fillsSpace : FillsSpace goldberg8XXII := by
  have h := _root_.GoldbergRevisited.goldberg8XXII_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg8XXII, hexF_image] at h
  exact h

theorem goldberg8XXIII_fillsSpace : FillsSpace goldberg8XXIII := by
  have h := _root_.GoldbergRevisited.goldberg8XXIII_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg8XXIII, hexF_image] at h
  exact h

theorem goldberg8XXII1_fillsSpace : FillsSpace goldberg8XXII1 := by
  have h := _root_.GoldbergRevisited.goldberg8XXII1_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg8XXII1, hexF_image] at h
  exact h

theorem goldberg8XXIII1_fillsSpace : FillsSpace goldberg8XXIII1 := by
  have h := _root_.GoldbergRevisited.goldberg8XXIII1_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg8XXIII1, hexF_image] at h
  exact h

theorem goldberg8IIs_fillsSpace (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) : FillsSpace (goldberg8IIs t r) := by
  exact _root_.GoldbergRevisited.goldberg8IIs_fillsSpace t r hn

theorem goldberg8IIIs_fillsSpace (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) : FillsSpace (goldberg8IIIs t r) := by
  have h := _root_.GoldbergRevisited.goldberg8IIIs_fillsSpace t r hn
  rw [_root_.GoldbergRevisited.goldberg8IIIs, hexF_image] at h
  exact h

theorem goldberg8IV_fillsSpace {w b c L dx : ℝ} (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) {n₀ n₁ n₂ d : ℝ} (hn : ¬ (n₀ = 0 ∧ n₁ = 0 ∧ n₂ = 0)) (hd : 2 * d = n₀ * dx + n₂ * L) : FillsSpace (goldberg8IV w b c L dx n₀ n₁ n₂ d) := by
  exact _root_.GoldbergRevisited.goldberg8IV_fillsSpace hw hb hc hL hn hd

theorem goldberg8V_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg8V lam) := by
  have h := _root_.GoldbergRevisited.goldberg8V_fillsSpace lam hl
  rw [_root_.GoldbergRevisited.goldberg8V, pcMap_image] at h
  exact h

theorem goldberg8XXIX_fillsSpace (lam : ℝ) (hl : 0 < lam) {n : Space} (hn : n ≠ 0) : FillsSpace (goldberg8XXIX lam n) := by
  have h := _root_.GoldbergRevisited.goldberg8XXIX_fillsSpace lam hl hn
  rw [_root_.GoldbergRevisited.goldberg8XXIX, _root_.GoldbergRevisited.goldberg8V, pcMap_image] at h
  exact h

theorem goldberg8VI0_fillsSpace : FillsSpace goldberg8VI0 := by
  exact _root_.GoldbergRevisited.goldberg8VI0_fillsSpace

theorem goldberg8VI0_image (A : Space ≃L[ℝ] Space) : FillsSpace (A '' goldberg8VI0) := by
  exact _root_.GoldbergRevisited.goldberg8VI0_image A

theorem goldberg8VII1_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) : FillsSpace (goldberg8VII1 a b) := by
  exact _root_.GoldbergRevisited.goldberg8VII1_fillsSpace hn

theorem goldberg8VII2_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) : FillsSpace (goldberg8VII2 a b) := by
  exact _root_.GoldbergRevisited.goldberg8VII2_fillsSpace hn

theorem goldberg8VII3_fillsSpace {a b : ℝ} (hn : ¬ (a = 0 ∧ b = 0)) : FillsSpace (goldberg8VII3 a b) := by
  exact _root_.GoldbergRevisited.goldberg8VII3_fillsSpace hn

theorem goldberg8VIII_fillsSpace : FillsSpace goldberg8VIII := by
  exact _root_.GoldbergRevisited.goldberg8VIII_fillsSpace

theorem goldberg8VIII_image (A : Space ≃L[ℝ] Space) (hA : ∀ z, A (swapXY z) = swapXY (A z)) : FillsSpace (A '' goldberg8VIII) := by
  exact _root_.GoldbergRevisited.goldberg8VIII_image A (fun z => by rw [sigXY_apply, sigXY_apply]; exact hA z)

theorem goldberg8IX_fillsSpace {a b u w L : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hw : 0 < w) (hL : 0 ≤ L) : FillsSpace (goldberg8IX a b u w L) := by
  exact _root_.GoldbergRevisited.goldberg8IX_fillsSpace ha hb hu hw hL

theorem goldberg8IXa_fillsSpace : FillsSpace goldberg8IXa := by
  exact _root_.GoldbergRevisited.goldberg8IXa_fillsSpace

theorem goldberg8IXa_image {a p q r s : ℝ} (h : a * (p * s - q * r) ≠ 0) : FillsSpace (yzMap a p q r s '' goldberg8IXa) := by
  have h' := _root_.GoldbergRevisited.goldberg8IXa_image h
  rw [show (⇑(gE h) : Space → Space) = yzMap a p q r s from funext fun z => gE_apply h z] at h'
  exact h'

theorem goldberg8X_fillsSpace : FillsSpace goldberg8X := by
  exact _root_.GoldbergRevisited.goldberg8X_fillsSpace

theorem goldberg8XI_fillsSpace : FillsSpace goldberg8XI := by
  exact _root_.GoldbergRevisited.goldberg8XI_fillsSpace

theorem goldberg8XII_fillsSpace : FillsSpace goldberg8XII := by
  exact _root_.GoldbergRevisited.goldberg8XII_fillsSpace

theorem goldberg8XIII_fillsSpace : FillsSpace goldberg8XIII := by
  exact _root_.GoldbergRevisited.goldberg8XIII_fillsSpace

theorem goldberg13III_fillsSpace : FillsSpace goldberg13III := by
  have h := _root_.GoldbergRevisited.goldberg13III_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg13III, hexF_image] at h
  exact h

theorem goldberg13III_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg13III) := by
  have h := _root_.GoldbergRevisited.c13_image ha hc
  rw [_root_.GoldbergRevisited.goldberg13III, hexF_image, dE_fun] at h
  exact h

theorem goldberg8XIV_fillsSpace : FillsSpace goldberg8XIV := by
  have h := _root_.GoldbergRevisited.goldberg8XIV_fillsSpace
  rw [_root_.GoldbergRevisited.goldberg8XIV, hexF_image] at h
  exact h

theorem goldberg8XIV_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg8XIV) := by
  have h := _root_.GoldbergRevisited.goldberg8XIV_image ha hc
  rw [_root_.GoldbergRevisited.goldberg8XIV, hexF_image, dE_fun] at h
  exact h

theorem goldberg8XV_fillsSpace : FillsSpace goldberg8XV := by
  exact _root_.GoldbergRevisited.goldberg8XV_fillsSpace

theorem goldberg8XVI_fillsSpace : FillsSpace goldberg8XVI := by
  exact _root_.GoldbergRevisited.goldberg8XVI_fillsSpace

theorem goldberg8XVII_fillsSpace : FillsSpace goldberg8XVII := by
  exact _root_.GoldbergRevisited.goldberg8XVII_fillsSpace

theorem goldberg8XVIII_fillsSpace : FillsSpace goldberg8XVIII := by
  exact _root_.GoldbergRevisited.goldberg8XVIII_fillsSpace

theorem goldberg8XIX_fillsSpace : FillsSpace goldberg8XIX := by
  exact _root_.GoldbergRevisited.goldberg8XIX_fillsSpace

theorem goldberg8XX_fillsSpace : FillsSpace goldberg8XX := by
  exact _root_.GoldbergRevisited.goldberg8XX_fillsSpace

theorem goldberg8XX_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg8XX) := by
  have h := _root_.GoldbergRevisited.goldberg8XX_image ha hc
  rw [dE_fun] at h
  exact h

theorem goldberg8XXI_fillsSpace : FillsSpace goldberg8XXI := by
  exact _root_.GoldbergRevisited.goldberg8XXI_fillsSpace

theorem goldberg8XXI_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg8XXI) := by
  have h := _root_.GoldbergRevisited.goldberg8XXI_image ha hc
  rw [dE_fun] at h
  exact h

theorem goldberg8XXI1_fillsSpace : FillsSpace goldberg8XXI1 := by
  exact _root_.GoldbergRevisited.goldberg8XXI1_fillsSpace

theorem goldberg8XXI1_image {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' goldberg8XXI1) := by
  have h := _root_.GoldbergRevisited.goldberg8XXI1_image ha hc
  rw [dE_fun] at h
  exact h

theorem goldberg8XXIV_fillsSpace {f H h : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) (hh : 0 < h) (hhH : h ≤ H) : FillsSpace (goldberg8XXIV f H h) := by
  exact _root_.GoldbergRevisited.goldberg8XXIV_fillsSpace hf0 hf1 hH hh hhH

theorem goldberg8XXV_fillsSpace {f H h : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) (hh : 0 < h) (hhH : h ≤ H) : FillsSpace (goldberg8XXV f H h) := by
  exact _root_.GoldbergRevisited.goldberg8XXV_fillsSpace hf0 hf1 hH hh hhH

theorem goldberg8XXVI_fillsSpace {f H h : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) (hh : 0 < h) (hhH : h ≤ H) : FillsSpace (goldberg8XXVI f H h) := by
  exact _root_.GoldbergRevisited.goldberg8XXVI_fillsSpace hf0 hf1 hH hh hhH

theorem goldberg8XXVII_fillsSpace : FillsSpace goldberg8XXVII := by
  exact _root_.GoldbergRevisited.goldberg8XXVII_fillsSpace

theorem goldberg8XXVII0_fillsSpace {f H h : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) (hh : 0 < h) (hhH : h ≤ H) : FillsSpace (goldberg8XXVII0 f H h) := by
  have h' := _root_.GoldbergRevisited.goldberg8XXVII0_fillsSpace hf0 hf1 hH hh hhH
  rw [_root_.GoldbergRevisited.goldberg8XXVII0, hexT_eq] at h'
  exact h'

theorem goldberg8XXVIIhex_fillsSpace {f H : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hH : 0 < H) : FillsSpace (goldberg8XXVIIhex f H) := by
  have h' := _root_.GoldbergRevisited.goldberg8XXVII0_fillsSpace hf0 hf1 hH hH le_rfl
  rw [_root_.GoldbergRevisited.goldberg8XXVII0, hexT_eq] at h'
  exact h'

theorem goldberg8XXVIII_fillsSpace {H : ℝ} (hH : 0 < H) (k : ℝ) : FillsSpace (goldberg8XXVIII H k) := by
  exact _root_.GoldbergRevisited.goldberg8XXVIII_fillsSpace hH k

theorem goldberg8XXX_fillsSpace (L : ℝ) (hL : 0 < L) : FillsSpace (goldberg8XXX L) := by
  exact _root_.GoldbergRevisited.goldberg8XXX_fillsSpace L hL

theorem goldberg8XXXI_fillsSpace : FillsSpace goldberg8XXXI := by
  exact _root_.GoldbergRevisited.goldberg8XXXI_fillsSpace

theorem goldberg8XXXII_fillsSpace : FillsSpace goldberg8XXXII := by
  exact _root_.GoldbergRevisited.goldberg8XXXII_fillsSpace

theorem goldberg8XXXIII_fillsSpace : FillsSpace goldberg8XXXIII := by
  exact _root_.GoldbergRevisited.goldberg8XXXIII_fillsSpace

theorem goldberg8XXXIV_fillsSpace : FillsSpace goldberg8XXXIV := by
  exact _root_.GoldbergRevisited.goldberg8XXXIV_fillsSpace

theorem goldberg8XXXV_fillsSpace : FillsSpace goldberg8XXXV := by
  exact _root_.GoldbergRevisited.goldberg8XXXV_fillsSpace

theorem goldberg7XXXVI_fillsSpace : FillsSpace goldberg7XXXVI := by
  exact _root_.GoldbergRevisited.goldberg7XXXVI_fillsSpace

theorem goldberg8VIfam_image (e1 e2 : ℝ) (he1 : 0 < e1) (he2 : 0 < e2) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' gableFam e1 e2) := by
  exact _root_.GoldbergRevisited.goldberg8VIfam_image e1 e2 he1 he2 A

theorem goldberg8VI0fam_image (p q s : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' fusedFam p q s) := by
  have h := _root_.GoldbergRevisited.fusf_image p q s hp0 hp1 hq0 hq1 hs A
  rw [show ((LinearEquiv.refl ℝ Space : Space ≃ₗ[ℝ] Space) : Space → Space) = id from rfl, Set.image_id] at h
  exact h

theorem goldberg8VIIIfam_fillsSpace (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : FillsSpace (hexMap '' (beeFam r ∩ beeHalf)) := by
  have h := _root_.GoldbergRevisited.beefHalf_fillsSpace r hr0 hr1
  rw [hexF_image] at h
  exact h

theorem goldberg8IXfam_image (p1 q1 p2 q2 : ℝ) (h1 : 0 < p1) (h2 : 0 < q1) (h3 : 0 < p2) (h4 : 0 < q2) {a p q r s : ℝ} (h : a * (p * s - q * r) ≠ 0) : FillsSpace (yzMap a p q r s '' (cell12aFam p1 q1 p2 q2 ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0})) := by
  have h' := _root_.GoldbergRevisited.c12fHalf_image p1 q1 p2 q2 h1 h2 h3 h4 h
  rw [show (⇑(gE h) : Space → Space) = yzMap a p q r s from funext fun z => gE_apply h z] at h'
  exact h'

theorem goldberg13IIIfam_image (h : ℝ) (hh : 1 < h) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' (hexMap '' cell13Fam h)) := by
  have h' := _root_.GoldbergRevisited.c13f_image h hh ha hc
  rw [hexF_image, dE_fun] at h'
  exact h'

theorem goldberg8XIVfam_image (h : ℝ) (hh : 1 < h) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : FillsSpace (diagMap a c '' (hexMap '' (cell13Fam h ∩ t13cone))) := by
  have h' := _root_.GoldbergRevisited.c13fThird_image h hh ha hc
  rw [hexF_image, dE_fun] at h'
  exact h'

theorem goldberg8XXfam_image (c L : ℝ) (hc1 : 1 < c) (hc2 : c < 2) (hL : 0 < L) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (trap12VFam c L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0})) := by
  have h := _root_.GoldbergRevisited.trfHalf_image c L hc1 hc2 hL ha hk
  rw [dE_fun] at h
  exact h

theorem goldberg8XXIfam_image (f H1 H2 : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' join21Fam f H1 H2) := by
  have h := _root_.GoldbergRevisited.jnf_image f H1 H2 hf0 hf1 hH1 hH2 ha hk
  rw [show ((LinearEquiv.refl ℝ Space : Space ≃ₗ[ℝ] Space) : Space → Space) = id from rfl, Set.image_id] at h
  rw [dE_fun] at h
  exact h

theorem goldberg8XXI1fam_image (f H1 H2 d : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) (hd : 0 < d) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' join21iFam f H1 H2 d) := by
  have h := _root_.GoldbergRevisited.jnif_image f H1 H2 d hf0 hf1 hH1 hH2 hd ha hk
  rw [show ((LinearEquiv.refl ℝ Space : Space ≃ₗ[ℝ] Space) : Space → Space) = id from rfl, Set.image_id] at h
  rw [dE_fun] at h
  exact h

theorem goldberg8Ifam_image (p q e1 e2 : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (he1 : 0 < e1) (he2 : 0 < e2) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' hexGableFam p q e1 e2) := by
  exact _root_.GoldbergRevisited.goldberg8Ifam_image p q e1 e2 hp0 hp1 hq0 hq1 he1 he2 A

theorem goldberg8Is_image (p e t r : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (he : 0 < e) (hn : ¬ (t = 0 ∧ r = 0)) {a b c : ℝ} (h : a * b * c ≠ 0) : FillsSpace (yzMap a b 0 0 c '' goldberg8Is p p e e 0 t r ((t + r) / 2)) := by
  have h0 : a * (b * c - 0 * 0) ≠ 0 := by rw [mul_zero, sub_zero, ← mul_assoc]; exact h
  have h' := _root_.GoldbergRevisited.hexGableHalfA p e t r hp0 hp1 he hn h0
  rw [show (⇑(gE h0) : Space → Space) = yzMap a b 0 0 c from funext fun z => gE_apply h0 z] at h'
  exact h'

theorem goldberg8Is_image2 (e1 e2 t r : ℝ) (he1 : 0 < e1) (he2 : 0 < e2) (hn : ¬ (t = 0 ∧ r = 0)) {a b c : ℝ} (h : a * b * c ≠ 0) : FillsSpace (yzMap a b 0 0 c '' goldberg8Is (1 / 2) (1 / 2) e1 e2 t 0 r ((t + r) / 2)) := by
  have h0 : a * (b * c - 0 * 0) ≠ 0 := by rw [mul_zero, sub_zero, ← mul_assoc]; exact h
  have h' := _root_.GoldbergRevisited.hexGableHalfB e1 e2 t r he1 he2 hn h0
  rw [show (⇑(gE h0) : Space → Space) = yzMap a b 0 0 c from funext fun z => gE_apply h0 z] at h'
  exact h'

theorem goldberg8IIfam_fillsSpace (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : ConvexPos6 (hex2Pts a1 a2 b1 b2 p q)) : FillsSpace (hexPrism (hex2Pts a1 a2 b1 b2 p q) H) := by
  exact _root_.GoldbergRevisited.goldberg8IIfam_fillsSpace a1 a2 b1 b2 p q H hH hc

theorem goldberg8IIfam_imageX (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : ConvexPos6 (hex2Pts a1 a2 b1 b2 p q)) (c : ℝ) : FillsSpace (shearMap c 0 '' hexPrism (hex2Pts a1 a2 b1 b2 p q) H) := by
  have h := _root_.GoldbergRevisited.goldberg8IIfam_imageX a1 a2 b1 b2 p q H hH hc c
  rw [shE_fun] at h
  exact h

theorem goldberg8IIfam_imageY (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : ConvexPos6 (hex2Pts a1 a2 b1 b2 p q)) (c : ℝ) : FillsSpace (shearMap 0 c '' hexPrism (hex2Pts a1 a2 b1 b2 p q) H) := by
  have h := _root_.GoldbergRevisited.goldberg8IIfam_imageY a1 a2 b1 b2 p q H hH hc c
  rw [shE_fun] at h
  exact h

theorem goldberg8IIsfam_fillsSpace (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : ConvexPos6 (hex2Pts a1 a2 b1 b2 p q)) {cx sx : ℝ} (x0 y0 : ℝ) (hu : cx ^ 2 + sx ^ 2 = 1) (hsym : ∀ i, ∃ j, lineRefl cx sx x0 y0 (hex2Pts a1 a2 b1 b2 p q i) = hex2Pts a1 a2 b1 b2 p q j) (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) : FillsSpace (hexPrism (hex2Pts a1 a2 b1 b2 p q) H ∩ {z | inner ℝ (!₂[-sx * t, cx * t, r] : Space) z ≤ (cx * y0 - sx * x0) * t + r * H / 2}) := by
  exact _root_.GoldbergRevisited.goldberg8IIsfam_fillsSpace a1 a2 b1 b2 p q H hH hc x0 y0 hu hsym t r hn

theorem goldberg8IIIfam_image (a1 a2 : ℝ) (hc : ConvexPos6 (hex3Pts a1 a2)) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' hexPrism (hex3Pts a1 a2) 1)) := by
  have h := _root_.GoldbergRevisited.goldberg8IIIfam_image a1 a2 hc ha hk
  rw [hexF_image, dE_fun] at h
  exact h

theorem goldberg8IIIsfam_image (s : ℝ) (hc : ConvexPos6 (hex3Pts (1 - 2 * s) s)) (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' (hexPrism (hex3Pts (1 - 2 * s) s) 1 ∩ {z | inner ℝ (!₂[t, 2 * t, r] : Space) z ≤ t + r / 2}))) := by
  have h := _root_.GoldbergRevisited.goldberg8IIIsfam_image s hc t r hn ha hk
  rw [hexF_image, dE_fun] at h
  exact h

theorem goldberg8XXIIfam_image (f H1 H2 : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' join22Fam f H1 H2)) := by
  have h := _root_.GoldbergRevisited.j22f_image f H1 H2 hf0 hf1 hH1 hH2 ha hk
  rw [hexF_image, dE_fun] at h
  exact h

theorem goldberg8XXII1fam_image (f H1 H2 d : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) (hd : 0 < d) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' join22iFam f H1 H2 d)) := by
  have h := _root_.GoldbergRevisited.j22if_image f H1 H2 d hf0 hf1 hH1 hH2 hd ha hk
  rw [hexF_image, dE_fun] at h
  exact h

theorem goldberg8XXIIIfam_image (f H1 H2 : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' join23Fam f H1 H2)) := by
  have h := _root_.GoldbergRevisited.j23f_image f H1 H2 hf0 hf1 hH1 hH2 ha hk
  rw [hexF_image, dE_fun] at h
  exact h

theorem goldberg8XXIII1fam_image (f H1 H2 d : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2) (hd : 0 < d) {a k : ℝ} (ha : a ≠ 0) (hk : k ≠ 0) : FillsSpace (diagMap a k '' (hexMap '' join23iFam f H1 H2 d)) := by
  have h := _root_.GoldbergRevisited.j23if_image f H1 H2 d hf0 hf1 hH1 hH2 hd ha hk
  rw [hexF_image, dE_fun] at h
  exact h

theorem goldberg8I_faces : FaceData goldberg8I 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by
  exact _root_.GoldbergRevisited.fd_p8IPrism

theorem goldberg8II_faces : FaceData goldberg8II 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by
  exact _root_.GoldbergRevisited.fd_p8IIPrism

theorem goldberg8III_faces : FaceData goldberg8III 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by
  have h := faceData_image (_root_.GoldbergRevisited.fd_p8IIIPrism) hexF.toContinuousLinearEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquiv'] at h
  rw [hexF_image] at h
  exact h

theorem goldberg8I1_faces : FaceData goldberg8I1 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by
  have h := faceData_image (_root_.GoldbergRevisited.fd_p8I1Prism) hexF.toContinuousLinearEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquiv'] at h
  rw [hexF_image] at h
  exact h

theorem goldberg8I2_faces : FaceData goldberg8I2 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)] := by
  have h := faceData_image (_root_.GoldbergRevisited.fd_p8I2Prism) hexF.toContinuousLinearEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquiv'] at h
  rw [hexF_image] at h
  exact h

theorem goldberg8VI_faces : FaceData goldberg8VI 12 8 18 [(5, 4), (4, 4), (3, 0)] [(3, 12)] := by
  exact _root_.GoldbergRevisited.fd_gable

theorem goldberg8VI0_faces : FaceData goldberg8VI0 8 8 14 [(4, 4), (3, 4)] [(4, 4), (3, 4)] := by
  exact _root_.GoldbergRevisited.fd_fused

theorem goldberg8XXI_faces : FaceData goldberg8XXI 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)] := by
  exact _root_.GoldbergRevisited.fd_join21

theorem goldberg8XXI1_faces : FaceData goldberg8XXI1 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)] := by
  exact _root_.GoldbergRevisited.fd_join21i

theorem goldberg8XXII_faces : FaceData goldberg8XXII 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)] := by
  have h := faceData_image (_root_.GoldbergRevisited.fd_p8XXIIPrism) hexF.toContinuousLinearEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquiv'] at h
  rw [hexF_image] at h
  exact h

theorem goldberg8XXIII_faces : FaceData goldberg8XXIII 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)] := by
  have h := faceData_image (_root_.GoldbergRevisited.fd_p8XXIIIPrism) hexF.toContinuousLinearEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquiv'] at h
  rw [hexF_image] at h
  exact h

theorem goldberg8XXII1_faces : FaceData goldberg8XXII1 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)] := by
  have h := faceData_image (_root_.GoldbergRevisited.fd_p8XXIIiPrism) hexF.toContinuousLinearEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquiv'] at h
  rw [hexF_image] at h
  exact h

theorem goldberg8XXIII1_faces : FaceData goldberg8XXIII1 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)] := by
  have h := faceData_image (_root_.GoldbergRevisited.fd_p8XXIIIiPrism) hexF.toContinuousLinearEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquiv'] at h
  rw [hexF_image] at h
  exact h

theorem goldberg8V_faces (lam : ℝ) (hl : 0 < lam) : FaceData (goldberg8V lam) 6 8 12 [(3, 8)] [(4, 6), (3, 0)] := by
  have h := faceData_image (_root_.GoldbergRevisited.fd_bipyramid) (pcMap lam hl)
  rw [pcMap_image] at h
  exact h

theorem goldberg8VI0_image_faces (A : Space ≃L[ℝ] Space) : FaceData (A '' goldberg8VI0) 8 8 14 [(4, 4), (3, 4)] [(4, 4), (3, 4)] := by
  exact faceData_image (_root_.GoldbergRevisited.fd_fused) A

theorem goldbergCut_faces : ∀ q ∈ ([(goldberg8VIII, 10, 8, 16, [(6, 1), (5, 0), (4, 5), (3, 2)], [(4, 2), (3, 8)]), (goldberg8IXa, 12, 8, 18, [(6, 2), (5, 0), (4, 6), (3, 0)], [(3, 12)]), (goldberg8X, 10, 8, 16, [(6, 1), (5, 0), (4, 5), (3, 2)], [(5, 1), (4, 0), (3, 9)]), (goldberg8XI, 9, 8, 15, [(5, 1), (4, 4), (3, 3)], [(5, 1), (4, 1), (3, 7)]), (goldberg8XII, 8, 8, 14, [(4, 4), (3, 4)], [(4, 4), (3, 4)]), (goldberg8XIII, 9, 8, 15, [(5, 1), (4, 4), (3, 3)], [(4, 3), (3, 6)]), (goldberg8XIV, 10, 8, 16, [(6, 1), (5, 0), (4, 5), (3, 2)], [(4, 2), (3, 8)]), (goldberg8XV, 11, 8, 17, [(6, 1), (5, 2), (4, 3), (3, 2)], [(4, 1), (3, 10)]), (goldberg8XVI, 10, 8, 16, [(6, 1), (5, 2), (4, 1), (3, 4)], [(4, 2), (3, 8)]), (goldberg8XVII, 12, 8, 18, [(6, 1), (5, 4), (4, 1), (3, 2)], [(3, 12)]), (goldberg8XVIII, 10, 8, 16, [(6, 1), (5, 2), (4, 1), (3, 4)], [(4, 2), (3, 8)]), (goldberg8XIX, 12, 8, 18, [(5, 4), (4, 4), (3, 0)], [(3, 12)]), (goldberg8XX, 12, 8, 18, [(6, 2), (5, 0), (4, 6), (3, 0)], [(3, 12)]), (goldberg8XXVII, 11, 8, 17, [(5, 3), (4, 4), (3, 1)], [(4, 1), (3, 10)]), (goldberg8XXXI, 10, 8, 16, [(5, 1), (4, 6), (3, 1)], [(4, 2), (3, 8)]), (goldberg8XXXII, 9, 8, 15, [(5, 1), (4, 4), (3, 3)], [(4, 3), (3, 6)]), (goldberg8XXXIII, 9, 8, 15, [(5, 2), (4, 2), (3, 4)], [(4, 3), (3, 6)]), (goldberg8XXXIV, 8, 8, 14, [(5, 1), (4, 2), (3, 5)], [(4, 4), (3, 4)]), (goldberg8XXXV, 7, 8, 13, [(4, 2), (3, 6)], [(4, 5), (3, 2)]), (goldberg7XXXVI, 8, 7, 13, [(4, 5), (3, 2)], [(4, 2), (3, 6)])] : List (Set Space × ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))), FaceData q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [_root_.GoldbergRevisited.fd_goldberg8VIII, _root_.GoldbergRevisited.fd_goldberg8IXa, _root_.GoldbergRevisited.fd_goldberg8X, _root_.GoldbergRevisited.fd_goldberg8XI, _root_.GoldbergRevisited.fd_goldberg8XII, _root_.GoldbergRevisited.fd_goldberg8XIII, _root_.GoldbergRevisited.fd_goldberg8XIV, _root_.GoldbergRevisited.fd_goldberg8XV, _root_.GoldbergRevisited.fd_goldberg8XVI, _root_.GoldbergRevisited.fd_goldberg8XVII, _root_.GoldbergRevisited.fd_goldberg8XVIII, _root_.GoldbergRevisited.fd_goldberg8XIX, _root_.GoldbergRevisited.fd_goldberg8XX, _root_.GoldbergRevisited.fd_goldberg8XXVII, _root_.GoldbergRevisited.fd_goldberg8XXXI, _root_.GoldbergRevisited.fd_goldberg8XXXII, _root_.GoldbergRevisited.fd_goldberg8XXXIII, _root_.GoldbergRevisited.fd_goldberg8XXXIV, _root_.GoldbergRevisited.fd_goldberg8XXXV, _root_.GoldbergRevisited.fd_goldberg7XXXVI]

theorem goldbergFam_faces : (∀ (V : Fin 6 → ℝ × ℝ) (H : ℝ), 0 < H → ConvexPos6 V → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (hexPrism V H)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (p q e1 e2 : ℝ), 0 < p → p < 1 → 0 < q → q < 1 → 0 < e1 → 0 < e2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (hexGableFam p q e1 e2)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (c t : ℝ), 0 < c → 0 ≤ t → t < 2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8I1fam c t)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (c t : ℝ), 0 < c → 0 ≤ t → t < 8 / 3 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8I2fam c t)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (e1 e2 : ℝ), 0 < e1 → 0 < e2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (gableFam e1 e2)) 12 8 18 [(5, 4), (4, 4), (3, 0)] [(3, 12)]) ∧ (∀ (p q s : ℝ), 0 < p → p < 1 → 0 < q → q < 1 → 0 < s → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (fusedFam p q s)) 8 8 14 [(4, 4), (3, 4)] [(4, 4), (3, 4)]) ∧
    (∀ (r : ℝ), 0 < r → r < 1 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (beeFam r ∩ beeHalf)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧ (∀ (a b u w L : ℝ), 0 < a → 0 < b → 0 < u → 0 < w → 0 < L → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8IX a b u w L)) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (p1 q1 p2 q2 : ℝ), 0 < p1 → 0 < q1 → 0 < p2 → 0 < q2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (cell12aFam p1 q1 p2 q2 ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0})) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧ (∀ (h : ℝ), 1 < h → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (cell13Fam h ∩ t13cone)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧ (∀ (c L : ℝ), 1 < c → c < 2 → 0 < L → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (trap12VFam c L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0})) 12 8 18 [(6, 2), (5, 0), (4, 6), (3, 0)] [(3, 12)]) ∧
    (∀ (f H1 H2 : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join21Fam f H1 H2)) 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)]) ∧ (∀ (f H1 H2 d : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → 0 < d → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join21iFam f H1 H2 d)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧ (∀ (f H1 H2 : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join22Fam f H1 H2)) 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)]) ∧ (∀ (f H1 H2 d : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → 0 < d → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join22iFam f H1 H2 d)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧ (∀ (f H1 H2 : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join23Fam f H1 H2)) 8 8 14 [(5, 1), (4, 2), (3, 5)] [(4, 4), (3, 4)]) ∧ (∀ (f H1 H2 d : ℝ), 0 < f → f < 1 / 2 → 0 < H1 → 0 < H2 → 0 < d → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (join23iFam f H1 H2 d)) 10 8 16 [(6, 1), (5, 0), (4, 5), (3, 2)] [(4, 2), (3, 8)]) ∧
    (∀ (f H h : ℝ), 0 < f → f < 1 / 2 → 0 < h → h < H → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8XXIV f H h)) 11 8 17 [(6, 2), (5, 2), (4, 0), (3, 4)] [(4, 1), (3, 10)]) ∧ (∀ (f H h : ℝ), 0 < f → f < 1 / 2 → 0 < h → h < H → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8XXV f H h)) 11 8 17 [(6, 2), (5, 2), (4, 0), (3, 4)] [(4, 1), (3, 10)]) ∧ (∀ (f H h : ℝ), 0 < f → f < 1 / 2 → 0 < h → h < H → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8XXVI f H h)) 11 8 17 [(6, 2), (5, 2), (4, 0), (3, 4)] [(4, 1), (3, 10)]) ∧ (∀ (f H h : ℝ), 0 < f → f < 1 / 3 → 0 < h → h * (2 - 3 * f) = H → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' (goldberg8XXVII0 f H h)) 9 8 15 [(5, 2), (4, 2), (3, 4)] [(4, 3), (3, 6)]) := by
  exact ⟨fun V H h0 h1 A => faceData_image (_root_.GoldbergRevisited.fdf_hexPrism V H h0 h1) A, fun p q e1 e2 h0 h1 h2 h3 h4 h5 A => faceData_image (_root_.GoldbergRevisited.fdf_hexGableFam p q e1 e2 h0 h1 h2 h3 h4 h5) A, fun c t h0 h1 h2 A => faceData_image (_root_.GoldbergRevisited.fdf_col1 c t h0 h1 h2) A, fun c t h0 h1 h2 A => faceData_image (_root_.GoldbergRevisited.fdf_col2 c t h0 h1 h2) A, fun e1 e2 h0 h1 A => faceData_image (_root_.GoldbergRevisited.fdf_gableFam e1 e2 h0 h1) A, fun p q s h0 h1 h2 h3 h4 A => faceData_image (_root_.GoldbergRevisited.fdf_fusedFam p q s h0 h1 h2 h3 h4) A, fun r h0 h1 A => faceData_image (_root_.GoldbergRevisited.fdf_bee r h0 h1) A, fun a b u w L h0 h1 h2 h3 h4 A => faceData_image (_root_.GoldbergRevisited.fdf_c12 a b u w L h0 h1 h2 h3 h4) A, fun p1 q1 p2 q2 h0 h1 h2 h3 A => faceData_image (_root_.GoldbergRevisited.fdf_c12a p1 q1 p2 q2 h0 h1 h2 h3) A, fun h h0 A => faceData_image (_root_.GoldbergRevisited.fdf_c13 h h0) A, fun c L h0 h1 h2 A => faceData_image (_root_.GoldbergRevisited.fdf_trap c L h0 h1 h2) A, fun f H1 H2 h0 h1 h2 h3 A => faceData_image (_root_.GoldbergRevisited.fdf_join21Fam f H1 H2 h0 h1 h2 h3) A, fun f H1 H2 d h0 h1 h2 h3 h4 A => faceData_image (_root_.GoldbergRevisited.fdf_join21iFam f H1 H2 d h0 h1 h2 h3 h4) A, fun f H1 H2 h0 h1 h2 h3 A => faceData_image (_root_.GoldbergRevisited.fdf_join22Fam f H1 H2 h0 h1 h2 h3) A, fun f H1 H2 d h0 h1 h2 h3 h4 A => faceData_image (_root_.GoldbergRevisited.fdf_join22iFam f H1 H2 d h0 h1 h2 h3 h4) A, fun f H1 H2 h0 h1 h2 h3 A => faceData_image (_root_.GoldbergRevisited.fdf_join23Fam f H1 H2 h0 h1 h2 h3) A, fun f H1 H2 d h0 h1 h2 h3 h4 A => faceData_image (_root_.GoldbergRevisited.fdf_join23iFam f H1 H2 d h0 h1 h2 h3 h4) A, fun f H h h0 h1 h2 h3 A => _root_.GoldbergRevisited.fdi_s4 f H h h0 h1 h2 h3 A, fun f H h h0 h1 h2 h3 A => _root_.GoldbergRevisited.fdi_s6 f H h h0 h1 h2 h3 A, fun f H h h0 h1 h2 h3 A => _root_.GoldbergRevisited.fdi_s3 f H h h0 h1 h2 h3 A, fun f H h h0 h1 h2 h3 A => _root_.GoldbergRevisited.fdi_s27 f H h h0 h1 h2 h3 A⟩

end Octahedra

end GoldbergRevisited
