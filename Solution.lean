module

public import Mathlib
public import GoldbergRevisited.Statement4
public import GoldbergRevisited.P4Entry
public import GoldbergRevisited.P4FaceData
public import GoldbergRevisited.P4ColFamily

@[expose] public section

/-!
# Goldberg Revisited, Part IV: Goldberg's space-filling octahedra fill space (proofs)

Each theorem of `Challenge.lean`, stated word for word, proved from the library (`GoldbergRevisited/P4*.lean`). The pieces
of `Challenge.lean` are the library's pieces, unfolded; the frame `hexF`, the stretch `pcMap` and the maps `dE`, `gE`, `uE`
of the library are the functions `hexMap`, `stretch111`, `diagMap`, `yzMap`, `axisMap` of the statements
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

theorem goldberg8VI_fillsSpace : FillsSpace goldberg8VI := by
  exact _root_.GoldbergRevisited.goldberg8VI_fillsSpace

theorem goldberg8VI_image {s k : ℝ} (h : s * s * (s + 3 * k) ≠ 0) : FillsSpace (axisMap s k '' goldberg8VI) := by
  have h' := _root_.GoldbergRevisited.goldberg8VI_image h
  rw [show (⇑(uE h) : Space → Space) = axisMap s k from funext fun z => uE_apply h z] at h'
  exact h'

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

theorem goldberg8XXVIII_fillsSpace {H : ℝ} (hH : 0 < H) (k : ℝ) : FillsSpace (goldberg8XXVIII H k) := by
  exact _root_.GoldbergRevisited.goldberg8XXVIII_fillsSpace hH k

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

end Octahedra

end GoldbergRevisited
