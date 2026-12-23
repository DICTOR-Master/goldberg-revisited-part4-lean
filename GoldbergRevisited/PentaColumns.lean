module

public import GoldbergRevisited.PentaPrisms
public import GoldbergRevisited.HexaCertXVI  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 1974 pentahedra 5-XI to 5-XIV: every member fills space

All pieces lie in the column over the equilateral triangle `O₁ = (0, 0)`, `O₂ = (1, 0)`, `O₃ = (1/2, √3/2)` (edge
1) with vertical lateral direction (Goldberg, "The space-filling pentahedra II", 1974, Figs. 1-3: screw columns of
an equilateral prism).

* **5-XII** (`a, h ≥ 0`, `a + h > 0`; `h = 0` is the family-1 tetrahedron): the truncated prism between the heights
  `ℓ₀ = (0, a, 2a)` and `ℓ₁ = (3a + h, a + h, 2a + h)`. The screw `S` (rotation by 120 degrees about the column axis,
  `O₁ → O₂ → O₃`, with rise `a + h`) carries it onto the truncated prism between `ℓ₁` and `ℓ₂`, and that onto the one
  between `ℓ₂` and `ℓ₃ = ℓ₀ + 3 (a + h)`: three congruent pieces per screw period (Goldberg's p = 3). The three
  together form a prism with parallel ends, which fills space (`tp_stack3_fillsSpace`).
* **5-XIV-1, 5-XIV-0** (`p, q, f ≥ 0`, `p + q + f > 0`): the same with `ℓ₀ = (0, p, p + q)`,
  `ℓ₁ = (2p + q + f, 2p + 2q + f, p + q + f)` and the screw in the other sense (`O₁ → O₃ → O₂`), rise `p + q + f`.
* **5-XIII-1, 5-XIII-0** (`0 ≤ k ≤ h`): 5-XII is cut at the heights `m = ((3a + h)/2, a + h - k, 2a + k)`; the
  half-turn about the horizontal line through `O₁` and the midpoint of `O₂ O₃` at height `(3a + h)/2` (Goldberg's
  axis Y-Y) carries the lower part onto the upper part (`tp_split_fillsSpace`).
* **5-XI** (`a > 0`, `0 < l < 1`): the family-1 tetrahedron `A (O₁, 0)`, `D (O₂, a)`, `C' (O₃, 2a)`, `D' (O₁, 3a)`
  (5-XII with `h = 0`) is cut by the plane through its 2-fold axis X-X (the horizontal line through `O₁` and the
  midpoint of `O₂ O₃` at height `3a/2`) and the point `B` of `AC'` with `C'B = l · C'A`. The plane is
  `N · z = 3a(1 - l)/4` with `N = (κ, -√3 κ, (1 - l)/2)`, `κ = a (1/4 - l)`; `A`, `D` lie on one side, `C'`, `D'` on
  the other, and the edges cross it at `B`, `C`, `E`, `F`, so by the clipping lemma the part of the tetrahedron on
  the side of `A` is the convex hull of `A, B, C, D, E, F` (Goldberg's piece). The half-turn about X-X exchanges
  the two parts (`fillsSpace_of_split2`).
-/

namespace GoldbergRevisited

open Set

theorem sqrt3_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- the equilateral triangle of the column -/
noncomputable def oc : Fin 3 → Space := ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1 / 2, √3 / 2, 0]]

theorem oc_det : rdet (oc 1 - oc 0) (oc 2 - oc 0) dz ≠ 0 := by
  have : rdet (oc 1 - oc 0) (oc 2 - oc 0) dz = √3 / 2 := by simp [rdet, oc, dz]
  rw [this]; positivity

/-- the rotation by 120 degrees about the vertical axis through `(1/2, √3/6)`, `O₁ → O₂ → O₃` (linear part) -/
noncomputable def rot120 : Fin 3 → Fin 3 → ℝ := ![![-1 / 2, -(√3 / 2), 0], ![√3 / 2, -1 / 2, 0], ![0, 0, 1]]

/-- the rotation by 240 degrees, `O₁ → O₃ → O₂` (linear part) -/
noncomputable def rot240 : Fin 3 → Fin 3 → ℝ := ![![-1 / 2, √3 / 2, 0], ![-(√3 / 2), -1 / 2, 0], ![0, 0, 1]]

/-- the half-turn about the horizontal line through `O₁` and the midpoint of `O₂ O₃` (linear part) -/
noncomputable def refl30 : Fin 3 → Fin 3 → ℝ := ![![1 / 2, √3 / 2, 0], ![√3 / 2, -1 / 2, 0], ![0, 0, -1]]

theorem rot120_ortho : OrthoR rot120 := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [rot120] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3']

theorem rot240_ortho : OrthoR rot240 := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [rot240] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3']

theorem refl30_ortho : OrthoR refl30 := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [refl30] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3']

/-! ## 5-XII -/

def l0 (a : ℝ) : Fin 3 → ℝ := ![0, a, 2 * a]
def l1 (a h : ℝ) : Fin 3 → ℝ := ![3 * a + h, a + h, 2 * a + h]
def l2 (a h : ℝ) : Fin 3 → ℝ := ![3 * a + 2 * h, 4 * a + 2 * h, 2 * a + 2 * h]

theorem image_tp12a (a h : ℝ) :
    isoR rot120 rot120_ortho !₂[1, 0, a + h] '' tp oc dz (l0 a) (l1 a h) = tp oc dz (l1 a h) (l2 a h) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [image_tp _ (Equiv.swap 0 1 * Equiv.swap 1 2) (u' := l1 a h) (v' := l2 a h)]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot120, oc, l0, l1, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot120, oc, l1, l2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

theorem image_tp12b (a h : ℝ) :
    isoR rot120 rot120_ortho !₂[1, 0, a + h] '' tp oc dz (l1 a h) (l2 a h) =
      tp oc dz (l2 a h) (fun i => l0 a i + 3 * (a + h)) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [image_tp _ (Equiv.swap 0 1 * Equiv.swap 1 2) (u' := l2 a h) (v' := fun i => l0 a i + 3 * (a + h))]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot120, oc, l1, l2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot120, oc, l0, l2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

/-- the truncated prism of 5-XII fills space (`a, h ≥ 0`, `a + h > 0`) -/
theorem tp12_fillsSpace (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hah : 0 < a + h) :
    FillsSpace (tp oc dz (l0 a) (l1 a h)) := by
  refine tp_stack3_fillsSpace oc dz oc_det (ℓ₂ := l2 a h) (ℓ₃ := fun i => l0 a i + 3 * (a + h)) ?_ ?_ ?_
    (tp_prism_fillsSpace oc dz oc_det (l0 a) (T := 3 * (a + h)) (by positivity)) _ (image_tp12a a h)
    (image_tp12b a h)
  · intro i; fin_cases i <;> simp [l0, l1] <;> linarith
  · intro i; fin_cases i <;> simp [l1, l2] <;> linarith
  · intro i; fin_cases i <;> simp [l0, l2] <;> linarith

theorem g5XII_eq (a h : ℝ) : goldberg5XII a h = tp oc dz (l0 a) (l1 a h) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : oc 0 + l0 a 0 • dz = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c1 : oc 1 + l0 a 1 • dz = !₂[1, 0, a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c2 : oc 2 + l0 a 2 • dz = !₂[1 / 2, √3 / 2, 2 * a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c3 : oc 0 + l1 a h 0 • dz = !₂[0, 0, 3 * a + h] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  have c4 : oc 1 + l1 a h 1 • dz = !₂[1, 0, a + h] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  have c5 : oc 2 + l1 a h 2 • dz = !₂[1 / 2, √3 / 2, 2 * a + h] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

/-- **5-XII: every member fills space** -/
theorem g5XII_fillsSpace (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hah : 0 < a + h) :
    FillsSpace (goldberg5XII a h) := by
  rw [g5XII_eq]; exact tp12_fillsSpace a h ha hh hah

/-! ## 5-XIII -/

noncomputable def m13 (a h k : ℝ) : Fin 3 → ℝ := ![(3 * a + h) / 2, a + h - k, 2 * a + k]

theorem image_tp13 (a h k : ℝ) :
    isoR refl30 refl30_ortho !₂[0, 0, 3 * a + h] '' tp oc dz (l0 a) (m13 a h k) = tp oc dz (m13 a h k) (l1 a h) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [image_tp _ (Equiv.swap 1 2) (u' := l1 a h) (v' := m13 a h k), tp_comm]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, refl30, oc, l0, l1, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, refl30, oc, m13, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

theorem tp13_fillsSpace (a h k : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hah : 0 < a + h) (hk0 : 0 ≤ k) (hkh : k ≤ h) :
    FillsSpace (tp oc dz (l0 a) (m13 a h k)) := by
  refine tp_split_fillsSpace oc dz oc_det (w := l1 a h) ?_ ?_ (tp12_fillsSpace a h ha hh hah) _ (image_tp13 a h k)
  · intro i; fin_cases i <;> simp [l0, m13] <;> linarith
  · intro i; fin_cases i <;> simp [l1, m13] <;> linarith

theorem g5XIII1_eq (a h k : ℝ) : goldberg5XIII1 a h k = tp oc dz (l0 a) (m13 a h k) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : oc 0 + l0 a 0 • dz = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c1 : oc 1 + l0 a 1 • dz = !₂[1, 0, a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c2 : oc 2 + l0 a 2 • dz = !₂[1 / 2, √3 / 2, 2 * a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c3 : oc 0 + m13 a h k 0 • dz = !₂[0, 0, (3 * a + h) / 2] := by ext j; fin_cases j <;> simp [oc, m13, dz]
  have c4 : oc 1 + m13 a h k 1 • dz = !₂[1, 0, a + h - k] := by ext j; fin_cases j <;> simp [oc, m13, dz]
  have c5 : oc 2 + m13 a h k 2 • dz = !₂[1 / 2, √3 / 2, 2 * a + k] := by ext j; fin_cases j <;> simp [oc, m13, dz]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem g5XIII0_eq (a h : ℝ) : goldberg5XIII0 a h = tp oc dz (l0 a) (m13 a h 0) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : oc 0 + l0 a 0 • dz = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c1 : oc 1 + l0 a 1 • dz = !₂[1, 0, a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c2 : oc 2 + l0 a 2 • dz = !₂[1 / 2, √3 / 2, 2 * a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c3 : oc 0 + m13 a h 0 0 • dz = !₂[0, 0, (3 * a + h) / 2] := by ext j; fin_cases j <;> simp [oc, m13, dz]
  have c4 : oc 1 + m13 a h 0 1 • dz = !₂[1, 0, a + h] := by ext j; fin_cases j <;> simp [oc, m13, dz]
  have c5 : oc 2 + m13 a h 0 2 • dz = !₂[1 / 2, √3 / 2, 2 * a] := by ext j; fin_cases j <;> simp [oc, m13, dz]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

/-! ## 5-XIV -/

def n0 (p q : ℝ) : Fin 3 → ℝ := ![0, p, p + q]
def n1 (p q f : ℝ) : Fin 3 → ℝ := ![2 * p + q + f, 2 * p + 2 * q + f, p + q + f]
def n2 (p q f : ℝ) : Fin 3 → ℝ := ![3 * p + 3 * q + 2 * f, 2 * p + 2 * q + 2 * f, 3 * p + 2 * q + 2 * f]

theorem image_tp14a (p q f : ℝ) :
    isoR rot240 rot240_ortho !₂[1 / 2, √3 / 2, p + q + f] '' tp oc dz (n0 p q) (n1 p q f) =
      tp oc dz (n1 p q f) (n2 p q f) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [image_tp _ (Equiv.swap 1 2 * Equiv.swap 0 1) (u' := n1 p q f) (v' := n2 p q f)]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot240, oc, n0, n1, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot240, oc, n1, n2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

theorem image_tp14b (p q f : ℝ) :
    isoR rot240 rot240_ortho !₂[1 / 2, √3 / 2, p + q + f] '' tp oc dz (n1 p q f) (n2 p q f) =
      tp oc dz (n2 p q f) (fun i => n0 p q i + 3 * (p + q + f)) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [image_tp _ (Equiv.swap 1 2 * Equiv.swap 0 1) (u' := n2 p q f) (v' := fun i => n0 p q i + 3 * (p + q + f))]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot240, oc, n1, n2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, rot240, oc, n0, n2, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

theorem tp14_fillsSpace (p q f : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ f) (hpqf : 0 < p + q + f) :
    FillsSpace (tp oc dz (n0 p q) (n1 p q f)) := by
  refine tp_stack3_fillsSpace oc dz oc_det (ℓ₂ := n2 p q f) (ℓ₃ := fun i => n0 p q i + 3 * (p + q + f)) ?_ ?_ ?_
    (tp_prism_fillsSpace oc dz oc_det (n0 p q) (T := 3 * (p + q + f)) (by positivity)) _ (image_tp14a p q f)
    (image_tp14b p q f)
  · intro i; fin_cases i <;> simp [n0, n1] <;> linarith
  · intro i; fin_cases i <;> simp [n1, n2] <;> linarith
  · intro i; fin_cases i <;> simp [n0, n2] <;> linarith

theorem g5XIV1_eq (p q f : ℝ) : goldberg5XIV1 p q f = tp oc dz (n0 p q) (n1 p q f) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : oc 0 + n0 p q 0 • dz = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [oc, n0, dz]
  have c1 : oc 1 + n0 p q 1 • dz = !₂[1, 0, p] := by ext j; fin_cases j <;> simp [oc, n0, dz]
  have c2 : oc 2 + n0 p q 2 • dz = !₂[1 / 2, √3 / 2, p + q] := by ext j; fin_cases j <;> simp [oc, n0, dz]
  have c3 : oc 0 + n1 p q f 0 • dz = !₂[0, 0, 2 * p + q + f] := by ext j; fin_cases j <;> simp [oc, n1, dz]
  have c4 : oc 1 + n1 p q f 1 • dz = !₂[1, 0, 2 * p + 2 * q + f] := by ext j; fin_cases j <;> simp [oc, n1, dz]
  have c5 : oc 2 + n1 p q f 2 • dz = !₂[1 / 2, √3 / 2, p + q + f] := by ext j; fin_cases j <;> simp [oc, n1, dz]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem g5XIV0_eq (p q : ℝ) : goldberg5XIV0 p q = tp oc dz (n0 p q) (n1 p q 0) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : oc 0 + n0 p q 0 • dz = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [oc, n0, dz]
  have c1 : oc 1 + n0 p q 1 • dz = !₂[1, 0, p] := by ext j; fin_cases j <;> simp [oc, n0, dz]
  have c2 : oc 2 + n0 p q 2 • dz = !₂[1 / 2, √3 / 2, p + q] := by ext j; fin_cases j <;> simp [oc, n0, dz]
  have c3 : oc 0 + n1 p q 0 0 • dz = !₂[0, 0, 2 * p + q] := by ext j; fin_cases j <;> simp [oc, n1, dz]
  have c4 : oc 1 + n1 p q 0 1 • dz = !₂[1, 0, 2 * p + 2 * q] := by ext j; fin_cases j <;> simp [oc, n1, dz]
  have c5 : oc 2 + n1 p q 0 2 • dz = !₂[1 / 2, √3 / 2, p + q] := by ext j; fin_cases j <;> simp [oc, n1, dz]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

/-! ## 5-XI -/

/-- the normal of Goldberg's cut through the axis X-X -/
noncomputable def nXI (a l : ℝ) : Space := !₂[a * (1 / 4 - l), -(√3 * (a * (1 / 4 - l))), (1 - l) / 2]

/-- the half-turn about X-X -/
noncomputable def hXI (a : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR refl30 refl30_ortho !₂[0, 0, 3 * a]

theorem hXI_coord (a : ℝ) (z : Space) :
    hXI a z = !₂[z 0 / 2 + √3 / 2 * z 1, √3 / 2 * z 0 - z 1 / 2, 3 * a - z 2] := by
  ext j; fin_cases j <;> simp [hXI, isoR_coord, refl30] <;> ring

theorem hXI_hXI (a : ℝ) (z : Space) : hXI a (hXI a z) = z := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hXI_coord, hXI_coord]
  ext j; fin_cases j <;> simp
  · linear_combination (z 0 / 4) * h3
  · linear_combination (z 1 / 4) * h3

theorem fXI (a l : ℝ) (z : Space) :
    inner ℝ (nXI a l) z = a * (1 / 4 - l) * z 0 - √3 * (a * (1 / 4 - l)) * z 1 + (1 - l) / 2 * z 2 := by
  rw [inner3]; simp [nXI]; ring

theorem fXI_hXI (a l : ℝ) (z : Space) :
    inner ℝ (nXI a l) (hXI a z) = 2 * (3 * a * (1 - l) / 4) - inner ℝ (nXI a l) z := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [fXI, fXI, hXI_coord]
  simp
  linear_combination (-(a * (1 / 4 - l) * z 0) / 2) * h3

/-- the family-1 tetrahedron is 5-XII with `h = 0` -/
theorem tetXI_eq (a : ℝ) : tp oc dz (l0 a) (l1 a 0) =
    convexHull ℝ ({!₂[0, 0, 0], !₂[1, 0, a]} ∪ {!₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a]}) := by
  apply tp_eq_hull
  intro z
  have c0 : oc 0 + l0 a 0 • dz = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c1 : oc 1 + l0 a 1 • dz = !₂[1, 0, a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c2 : oc 2 + l0 a 2 • dz = !₂[1 / 2, √3 / 2, 2 * a] := by ext j; fin_cases j <;> simp [oc, l0, dz]
  have c3 : oc 0 + l1 a 0 0 • dz = !₂[0, 0, 3 * a] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  have c4 : oc 1 + l1 a 0 1 • dz = !₂[1, 0, a] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  have c5 : oc 2 + l1 a 0 2 • dz = !₂[1 / 2, √3 / 2, 2 * a] := by ext j; fin_cases j <;> simp [oc, l1, dz]
  rw [c0, c1, c2, c3, c4, c5]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

theorem image_tetXI (a : ℝ) : hXI a '' tp oc dz (l0 a) (l1 a 0) = tp oc dz (l0 a) (l1 a 0) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hXI, image_tp _ (Equiv.swap 1 2) (u' := l1 a 0) (v' := l0 a), tp_comm]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, refl30, oc, l0, l1, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;>
      simp [isoR_coord, refl30, oc, l0, l1, dz, Equiv.swap_apply_def] <;> first | ring1 | linarith [h3'] | nlinarith [h3, h3'])

/-- **5-XI: every member fills space** (`a > 0`, `0 < l < 1`) -/
theorem g5XI_fillsSpace (a l : ℝ) (ha : 0 < a) (hl0 : 0 < l) (hl1 : l < 1) : FillsSpace (goldberg5XI a l) := by
  have h3 := sqrt3_mul_self
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set Q := tp oc dz (l0 a) (l1 a 0) with hQdef
  set c := 3 * a * (1 - l) / 4 with hcdef
  have hf := isLinearMap_inner (nXI a l)
  -- the corners
  set A : Space := !₂[0, 0, 0]
  set D : Space := !₂[1, 0, a]
  set C' : Space := !₂[1 / 2, √3 / 2, 2 * a]
  set D' : Space := !₂[0, 0, 3 * a]
  set B : Space := !₂[(1 - l) / 2, (1 - l) * √3 / 2, 2 * a * (1 - l)]
  set C : Space := !₂[0, 0, 3 * a / 2]
  set E : Space := !₂[3 / 4, √3 / 4, 3 * a / 2]
  set F : Space := !₂[1 - l, 0, a + 2 * a * l]
  have hP : goldberg5XI a l = convexHull ℝ {A, B, C, D, E, F} := rfl
  have fA : inner ℝ (nXI a l) A = 0 := by simp [fXI, A]
  have fD : inner ℝ (nXI a l) D = 3 * a / 4 - 3 * a * l / 2 := by simp only [fXI, D]; simp; ring
  have fC' : inner ℝ (nXI a l) C' = 3 * a / 4 := by
    simp only [fXI, C']; simp; linear_combination (-(a * (1 / 4 - l)) / 2) * h3
  have fD' : inner ℝ (nXI a l) D' = 3 * a * (1 - l) / 2 := by simp only [fXI, D']; simp; ring
  have fB : inner ℝ (nXI a l) B = c := by
    simp only [fXI, B, hcdef]; simp; linear_combination (-(a * (1 / 4 - l)) * (1 - l) / 2) * h3
  have fC : inner ℝ (nXI a l) C = c := by simp only [fXI, C, hcdef]; simp; ring
  have fE : inner ℝ (nXI a l) E = c := by
    simp only [fXI, E, hcdef]; simp; linear_combination (-(a * (1 / 4 - l)) / 4) * h3
  have fF : inner ℝ (nXI a l) F = c := by simp only [fXI, F, hcdef]; simp; ring
  have hal : 0 < a * l := mul_pos ha hl0
  have hQ : FillsSpace Q := tp12_fillsSpace a 0 ha.le le_rfl (by linarith)
  have hQhull : Q = convexHull ℝ ({A, D} ∪ {C', D'}) := tetXI_eq a
  have hQv : Convex ℝ Q := convex_convexHull ℝ _
  have mA : A ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mD : D ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mC' : C' ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  have mD' : D' ∈ Q := by rw [hQhull]; exact subset_convexHull ℝ _ (by simp)
  -- the piece lies in the tetrahedron
  have hPQ : goldberg5XI a l ⊆ Q := by
    rw [hP]
    refine convexHull_min ?_ hQv
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mA
    · have := hQv mA mC' hl0.le (by linarith : (0 : ℝ) ≤ 1 - l) (by ring)
      convert this using 1; ext j; fin_cases j <;> simp [A, B, C'] <;> ring
    · have := hQv mA mD' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [A, C, D'] <;> ring
    · exact mD
    · have := hQv mD mC' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [D, E, C'] <;> ring
    · have := hQv mD mD' (by linarith : (0 : ℝ) ≤ 1 - l) hl0.le (by ring)
      convert this using 1; ext j; fin_cases j <;> simp [D, F, D'] <;> ring
  -- the piece lies on the side `f ≤ c`
  have hPf : ∀ z ∈ goldberg5XI a l, inner ℝ (nXI a l) z ≤ c := by
    intro z hz
    rw [hP] at hz
    refine (convexHull_min ?_ (convex_halfSpace_le hf c) hz : z ∈ {z | inner ℝ (nXI a l) z ≤ c})
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    simp only [mem_ofPred_eq]
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fA]; positivity
    · rw [fB]
    · rw [fC]
    · rw [fD, hcdef]; nlinarith
    · rw [fE]
    · rw [fF]
  -- the clipping lemma: the part `f ≤ c` of the tetrahedron is the piece
  have hclip : Q ∩ {z | inner ℝ (nXI a l) z ≤ c} ⊆ goldberg5XI a l := by
    rw [hQhull]
    have hPv : Convex ℝ (goldberg5XI a l) := convex_convexHull ℝ _
    have pA : A ∈ goldberg5XI a l := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pB : B ∈ goldberg5XI a l := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pC : C ∈ goldberg5XI a l := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pD : D ∈ goldberg5XI a l := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pE : E ∈ goldberg5XI a l := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    have pF : F ∈ goldberg5XI a l := by rw [hP]; exact subset_convexHull ℝ _ (by simp)
    refine clip_subset hf hPv ?_ ?_ ?_
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact ⟨pA, by rw [fA]; positivity⟩
      · exact ⟨pD, by rw [fD, hcdef]; nlinarith⟩
    · intro t ht
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · rw [fC', hcdef]; nlinarith
      · rw [fD', hcdef]; nlinarith
    · intro s hs t ht
      simp only [mem_insert_iff, mem_singleton_iff] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · rw [cross_eq_of hf (by rw [fA, fC']; positivity) (1 - l)
          (by ext j; fin_cases j <;> simp [A, B, C'] <;> ring) fB]; exact pB
      · rw [cross_eq_of hf (by rw [fA, fD']; nlinarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [A, C, D'] <;> ring) fC]; exact pC
      · rw [cross_eq_of hf (by rw [fD, fC']; nlinarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [D, E, C'] <;> ring) fE]; exact pE
      · rw [cross_eq_of hf (by rw [fD, fD']; nlinarith) l
          (by ext j; fin_cases j <;> simp [D, F, D'] <;> ring) fF]; exact pF
  have hQQ : hXI a '' Q = Q := image_tetXI a
  have hfh : ∀ z, inner ℝ (nXI a l) (hXI a z) = 2 * c - inner ℝ (nXI a l) z := fun z => fXI_hXI a l z
  have hN : nXI a l ≠ 0 := by
    intro h0
    have := congrArg (fun z : Space => z 2) h0
    simp [nXI] at this
    linarith
  refine fillsSpace_of_split2 hQ (hXI a) (by rw [hP]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ _) hPQ ?_ ?_ ?_
  · rw [← hQQ]; exact image_mono hPQ
  · intro z hz
    rcases le_or_gt (inner ℝ (nXI a l) z) c with hzc | hzc
    · exact Or.inl (hclip ⟨hz, hzc⟩)
    · right
      refine ⟨hXI a z, hclip ⟨?_, ?_⟩, hXI_hXI a z⟩
      · rw [← hQQ]; exact mem_image_of_mem _ hz
      · simp only [mem_ofPred_eq]; rw [hfh]; linarith
  · refine disjoint_interior_of_sides hN (c := c) hPf ?_
    rintro _ ⟨w, hw, rfl⟩
    have := hPf w hw
    show c ≤ inner ℝ (nXI a l) (hXI a w)
    rw [hfh]; linarith

end GoldbergRevisited
