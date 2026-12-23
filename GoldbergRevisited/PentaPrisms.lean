module

public import GoldbergRevisited.PentaCuts
public import GoldbergRevisited.HexaPrism  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 5-I, 5-II-1, 5-VIII-1 and 5-VIII-0: every member fills space

* **5-I** (every triangular prism): the prism is `tp O d 0 1` with base `O` and lateral edge `d`, a prism with
  parallel ends, so `tp_prism_fillsSpace` applies directly (the prism and its point reflection fill a
  parallelepiped: Goldberg 1972, Table II, n = 2).
* **5-II-1** (`0 ≤ s p ≤ h₀`): the piece is the truncated prism over the half-rhombus `(-p, 0)`, `(0, q)`, `(p, 0)`
  (lateral direction `z`) between the heights `(-s p, 0, s p)` and `(2 h₀ + s p, 2 h₀, 2 h₀ - s p)`. The half-turn
  `(x, y, z) ↦ (-x, y, 4 h₀ - z)` (Goldberg's half-turn `H` followed by his 180-degree screw) carries it onto the
  truncated prism between the second heights and the first heights raised by `4 h₀`; together they form a prism
  with parallel ends, which fills space.
* **5-VIII-1, 5-VIII-0** (`0 ≤ h c`, `3 h c ≤ W`; `W = 3 h c` is 5-VIII-0): the piece is the truncated prism over
  the right isosceles triangle `0`, `(0, h, 0)`, `(0, 0, h)` with lateral direction `x`, between the heights
  `(0, 0, h c)` (the leg plane `x = c z`) and `(x₀, x₀ + h c, x₀)` (the vertical cut `x - c y = x₀`,
  `x₀ = W/2 - h c/2`). The glide reflection `(x, y, z) ↦ (x + x₀, z, y)` carries it onto the truncated prism
  between the second heights and the first raised by `2 x₀`; together they form a prism with parallel ends. (The
  copies used here include mirror images; Goldberg's tiling by eight directly congruent copies is not needed.)
-/

namespace GoldbergRevisited

open Set

/-! ## 5-I -/

def o5I (b₁ c₁ c₂ : ℝ) : Fin 3 → Space := ![!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0]]

theorem g5I_eq (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) :
    goldberg5I b₁ c₁ c₂ d₁ d₂ d₃ = tp (o5I b₁ c₁ c₂) !₂[d₁, d₂, d₃] u9 (fun i => u9 i + 1) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : o5I b₁ c₁ c₂ 0 + u9 0 • !₂[d₁, d₂, d₃] = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o5I, u9]
  have c1 : o5I b₁ c₁ c₂ 1 + u9 1 • !₂[d₁, d₂, d₃] = !₂[b₁, 0, 0] := by ext j; fin_cases j <;> simp [o5I, u9]
  have c2 : o5I b₁ c₁ c₂ 2 + u9 2 • !₂[d₁, d₂, d₃] = !₂[c₁, c₂, 0] := by ext j; fin_cases j <;> simp [o5I, u9]
  have c3 : o5I b₁ c₁ c₂ 0 + (u9 0 + 1) • !₂[d₁, d₂, d₃] = !₂[d₁, d₂, d₃] := by
    ext j; fin_cases j <;> simp [o5I, u9]
  have c4 : o5I b₁ c₁ c₂ 1 + (u9 1 + 1) • !₂[d₁, d₂, d₃] = !₂[b₁ + d₁, d₂, d₃] := by
    ext j; fin_cases j <;> simp [o5I, u9]
  have c5 : o5I b₁ c₁ c₂ 2 + (u9 2 + 1) • !₂[d₁, d₂, d₃] = !₂[c₁ + d₁, c₂ + d₂, d₃] := by
    ext j; fin_cases j <;> simp [o5I, u9]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

/-- **5-I: every triangular prism fills space** -/
theorem g5I_fillsSpace (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) (hb : b₁ ≠ 0) (hc : c₂ ≠ 0) (hd : d₃ ≠ 0) :
    FillsSpace (goldberg5I b₁ c₁ c₂ d₁ d₂ d₃) := by
  rw [g5I_eq]
  refine tp_prism_fillsSpace _ _ ?_ u9 one_ne_zero
  have : rdet (o5I b₁ c₁ c₂ 1 - o5I b₁ c₁ c₂ 0) (o5I b₁ c₁ c₂ 2 - o5I b₁ c₁ c₂ 0) !₂[d₁, d₂, d₃] =
      b₁ * (c₂ * d₃) := by
    simp [rdet, o5I]
  rw [this]
  exact mul_ne_zero hb (mul_ne_zero hc hd)

/-! ## 5-II-1 -/

def o2 (p q : ℝ) : Fin 3 → Space := ![!₂[-p, 0, 0], !₂[0, q, 0], !₂[p, 0, 0]]
def dz : Space := !₂[0, 0, 1]
def u2 (p s : ℝ) : Fin 3 → ℝ := ![-(s * p), 0, s * p]
def v2 (p s h₀ : ℝ) : Fin 3 → ℝ := ![2 * h₀ + s * p, 2 * h₀, 2 * h₀ - s * p]

/-- the half-turn about the `y`-direction -/
def halfTurnY : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]

theorem halfTurnY_ortho : OrthoR halfTurnY := by
  simp only [OrthoR, halfTurnY]; norm_num

theorem g5II1_eq (p q s h₀ : ℝ) : goldberg5II1 p q s h₀ = tp (o2 p q) dz (u2 p s) (v2 p s h₀) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : o2 p q 0 + u2 p s 0 • dz = !₂[-p, 0, -(s * p)] := by ext j; fin_cases j <;> simp [o2, u2, dz]
  have c1 : o2 p q 1 + u2 p s 1 • dz = !₂[0, q, 0] := by ext j; fin_cases j <;> simp [o2, u2, dz]
  have c2 : o2 p q 2 + u2 p s 2 • dz = !₂[p, 0, s * p] := by ext j; fin_cases j <;> simp [o2, u2, dz]
  have c3 : o2 p q 0 + v2 p s h₀ 0 • dz = !₂[-p, 0, 2 * h₀ + s * p] := by
    ext j; fin_cases j <;> simp [o2, v2, dz]
  have c4 : o2 p q 1 + v2 p s h₀ 1 • dz = !₂[0, q, 2 * h₀] := by ext j; fin_cases j <;> simp [o2, v2, dz]
  have c5 : o2 p q 2 + v2 p s h₀ 2 • dz = !₂[p, 0, 2 * h₀ - s * p] := by
    ext j; fin_cases j <;> simp [o2, v2, dz]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem image_tp2 (p q s h₀ : ℝ) :
    isoR halfTurnY halfTurnY_ortho !₂[0, 0, 4 * h₀] '' tp (o2 p q) dz (u2 p s) (v2 p s h₀) =
      tp (o2 p q) dz (v2 p s h₀) (fun i => u2 p s i + 4 * h₀) := by
  rw [image_tp _ (Equiv.swap 0 2) (u' := fun i => u2 p s i + 4 * h₀) (v' := v2 p s h₀), tp_comm]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;> simp [isoR_coord, halfTurnY, o2, u2, dz, Equiv.swap_apply_def] <;> ring)
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;> simp [isoR_coord, halfTurnY, o2, v2, dz, Equiv.swap_apply_def] <;> ring)

/-- **5-II-1: every member fills space** (`p, q ≠ 0`, `0 ≤ s p ≤ h₀`, `h₀ > 0`) -/
theorem g5II1_fillsSpace (p q s h₀ : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hsp : 0 ≤ s * p) (hu : s * p ≤ h₀)
    (hh : 0 < h₀) : FillsSpace (goldberg5II1 p q s h₀) := by
  rw [g5II1_eq]
  have hO : rdet (o2 p q 1 - o2 p q 0) (o2 p q 2 - o2 p q 0) dz ≠ 0 := by
    have : rdet (o2 p q 1 - o2 p q 0) (o2 p q 2 - o2 p q 0) dz = -2 * (p * q) := by simp [rdet, o2, dz]; ring
    rw [this]; exact mul_ne_zero (by norm_num) (mul_ne_zero hp hq)
  refine tp_split_fillsSpace (o2 p q) dz hO ?_ ?_ (tp_prism_fillsSpace (o2 p q) dz hO (u2 p s)
    (T := 4 * h₀) (by positivity)) _ (image_tp2 p q s h₀)
  · intro i; fin_cases i <;> simp [u2, v2] <;> linarith
  · intro i; fin_cases i <;> simp [u2, v2] <;> linarith

/-! ## 5-VIII-1 and 5-VIII-0 -/

def o8 (h : ℝ) : Fin 3 → Space := ![!₂[0, 0, 0], !₂[0, h, 0], !₂[0, 0, h]]
def dx : Space := !₂[1, 0, 0]
def u8 (h c : ℝ) : Fin 3 → ℝ := ![0, 0, h * c]
noncomputable def v8 (h c W : ℝ) : Fin 3 → ℝ := ![W / 2 - h * c / 2, W / 2 - h * c / 2 + h * c, W / 2 - h * c / 2]

/-- the reflection exchanging `y` and `z` -/
def swapYZ : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

theorem swapYZ_ortho : OrthoR swapYZ := by
  simp only [OrthoR, swapYZ]; norm_num

theorem image_tp8 (h c W : ℝ) :
    isoR swapYZ swapYZ_ortho !₂[W / 2 - h * c / 2, 0, 0] '' tp (o8 h) dx (u8 h c) (v8 h c W) =
      tp (o8 h) dx (v8 h c W) (fun i => u8 h c i + 2 * (W / 2 - h * c / 2)) := by
  rw [image_tp _ (Equiv.swap 1 2) (u' := v8 h c W) (v' := fun i => u8 h c i + 2 * (W / 2 - h * c / 2))]
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;> simp [isoR_coord, swapYZ, o8, u8, v8, dx, Equiv.swap_apply_def] <;> ring)
  · intro i
    fin_cases i <;> (ext j; fin_cases j <;> simp [isoR_coord, swapYZ, o8, u8, v8, dx, Equiv.swap_apply_def] <;> ring)

theorem o8_det (h : ℝ) (hh : h ≠ 0) : rdet (o8 h 1 - o8 h 0) (o8 h 2 - o8 h 0) dx ≠ 0 := by
  have : rdet (o8 h 1 - o8 h 0) (o8 h 2 - o8 h 0) dx = h * h := by simp [rdet, o8, dx]
  rw [this]; exact mul_ne_zero hh hh

/-- the quarter of the trapezoidal prism fills space (`h ≠ 0`, `0 ≤ h c`, `3 h c ≤ W`, `h c < W`) -/
theorem tp8_fillsSpace (h c W : ℝ) (hh : h ≠ 0) (hc : 0 ≤ h * c) (hW : 3 * (h * c) ≤ W) (hW0 : h * c < W) :
    FillsSpace (tp (o8 h) dx (u8 h c) (v8 h c W)) := by
  refine tp_split_fillsSpace (o8 h) dx (o8_det h hh) ?_ ?_ (tp_prism_fillsSpace (o8 h) dx (o8_det h hh)
    (u8 h c) (T := 2 * (W / 2 - h * c / 2)) (by intro h0; linarith)) _ (image_tp8 h c W)
  · intro i; fin_cases i <;> simp [u8, v8] <;> linarith
  · intro i; fin_cases i <;> simp [u8, v8] <;> linarith

theorem g5VIII1_eq (h c W : ℝ) : goldberg5VIII1 h c W = tp (o8 h) dx (u8 h c) (v8 h c W) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : o8 h 0 + u8 h c 0 • dx = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o8, u8, dx]
  have c1 : o8 h 1 + u8 h c 1 • dx = !₂[0, h, 0] := by ext j; fin_cases j <;> simp [o8, u8, dx]
  have c2 : o8 h 2 + u8 h c 2 • dx = !₂[h * c, 0, h] := by ext j; fin_cases j <;> simp [o8, u8, dx]
  have c3 : o8 h 0 + v8 h c W 0 • dx = !₂[W / 2 - h * c / 2, 0, 0] := by ext j; fin_cases j <;> simp [o8, v8, dx]
  have c4 : o8 h 1 + v8 h c W 1 • dx = !₂[W / 2 + h * c / 2, h, 0] := by
    ext j; fin_cases j <;> simp [o8, v8, dx] <;> ring
  have c5 : o8 h 2 + v8 h c W 2 • dx = !₂[W / 2 - h * c / 2, 0, h] := by ext j; fin_cases j <;> simp [o8, v8, dx]
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

theorem g5VIII0_eq (h c : ℝ) : goldberg5VIII0 h c = tp (o8 h) dx (u8 h c) (v8 h c (3 * (h * c))) := by
  symm
  apply tp_eq_hull
  intro z
  have c0 : o8 h 0 + u8 h c 0 • dx = !₂[0, 0, 0] := by ext j; fin_cases j <;> simp [o8, u8, dx]
  have c1 : o8 h 1 + u8 h c 1 • dx = !₂[0, h, 0] := by ext j; fin_cases j <;> simp [o8, u8, dx]
  have c2 : o8 h 2 + u8 h c 2 • dx = !₂[h * c, 0, h] := by ext j; fin_cases j <;> simp [o8, u8, dx]
  have c3 : o8 h 0 + v8 h c (3 * (h * c)) 0 • dx = !₂[h * c, 0, 0] := by
    ext j; fin_cases j <;> simp [o8, v8, dx] <;> ring
  have c4 : o8 h 1 + v8 h c (3 * (h * c)) 1 • dx = !₂[2 * (h * c), h, 0] := by
    ext j; fin_cases j <;> simp [o8, v8, dx] <;> ring
  have c5 : o8 h 2 + v8 h c (3 * (h * c)) 2 • dx = !₂[h * c, 0, h] := by
    ext j; fin_cases j <;> simp [o8, v8, dx] <;> ring
  rw [c0, c1, c2, c3, c4, c5]
  all_goals (simp only [mem_insert_iff, mem_singleton_iff] <;> tauto)

/-- **5-VIII-1: every member fills space** -/
theorem g5VIII1_fillsSpace (h c W : ℝ) (hh : 0 < h) (hc : 0 < c) (hW : 3 * (h * c) < W) :
    FillsSpace (goldberg5VIII1 h c W) := by
  rw [g5VIII1_eq]
  have : 0 < h * c := mul_pos hh hc
  exact tp8_fillsSpace h c W hh.ne' this.le hW.le (by linarith)

/-- **5-VIII-0: every member fills space** -/
theorem g5VIII0_fillsSpace (h c : ℝ) (hh : 0 < h) (hc : 0 < c) : FillsSpace (goldberg5VIII0 h c) := by
  rw [g5VIII0_eq]
  have : 0 < h * c := mul_pos hh hc
  exact tp8_fillsSpace h c _ hh.ne' this.le le_rfl (by linarith)

end GoldbergRevisited
