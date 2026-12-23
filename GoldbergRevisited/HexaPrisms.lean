module

public import GoldbergRevisited.HexaPrism
public import GoldbergRevisited.PentaCuts
public import GoldbergRevisited.PentaPrisms
public import GoldbergRevisited.Statement
public import GoldbergRevisited.HexaLattice  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's truncated quadrilateral prisms 6-II-1, 6-III-1, 6-III-0, 6-IV-1, 6-IV-0, 6-V-1, 6-V-0: every member
fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §3 and table p. 100. Each piece is a truncated
prism over a parallelogram (`pr`, `HexaPrism.lean`), and Goldberg's construction stacks congruent copies into a
prism with parallel ends, which is a parallelepiped (`parallelepiped_fillsSpace`); `pr_stack2_fillsSpace` then gives
the piece. Every step is proved for all parameters at once.

* **6-V-1, 6-V-0** (two twist segments). Base the square `[-1, 1]²` in `z = 0`, lateral direction `z`. The piece
  lies between `z = α x + β y` and `z = -α x - β y + 2 t`; the half-turn about the `z`-axis followed by the advance
  `2 t` carries it onto the part between `z = -α x - β y + 2 t` and `z = α x + β y + 4 t`; the two form the
  parallelepiped between `z = α x + β y` and `z = α x + β y + 4 t`. Range: `|α| + |β| ≤ t` (Goldberg: `>`; `=` with
  `t = α + β` is 6-V-0).
* **6-IV-1, 6-IV-0** (one twist segment). The piece lies between `z = α x + β y` and its image `z = -β x + α y + t`
  under the twist (the quarter-turn about the `z`-axis with advance `t`); the twist carries it onto the next
  segment, between `z = -β x + α y + t` and `z = -α x - β y + 2 t`, and the two form the 6-V-1 piece with the same
  `α, β, t`. Range: `2 |α|, 2 |β| ≤ t` (equivalently `|α + β| + |α - β| ≤ t`; `t = 2 α` is 6-IV-0).
* **6-II-1** (rhombic section). Base the rhombus `(±p, 0)`, `(0, ±q)`; the piece lies between `z = s x` and
  `z = h - s x`; the half-turn about the `z`-axis with advance `h` carries it onto the part between `z = h - s x` and
  `z = 2 h + s x`; the two form a parallelepiped. Range `p, q, s > 0`, `2 s p ≤ h` (`=` is 6-II-0).
* **6-III-1, 6-III-0** (trapezoidal section, cut through the axis). Lateral direction `x`, base the rectangle
  `-m ≤ y ≤ m`, `0 ≤ z ≤ H` in the plane `x = 0`. The isosceles trapezoidal prism lies between `x = -(x₀ + c z)` and
  `x = x₀ + c z` (`c = (X - x₀) / H`); its point reflection in the midpoint `((x₀ + X)/2, 0, H/2)` of a slanted face
  carries it onto the part between `x = x₀ + c z` and `x = x₀ + 2 X - c z`, and the two form a parallelepiped. The
  piece is the part of the trapezoidal prism between the plane `x = k y` and `x = x₀ + c z`; the half-turn about
  the `z`-axis exchanges it with the other part. Range `0 < x₀ < X`, `H, m > 0`, `0 ≤ k`, `k m ≤ x₀` (`=` is 6-III-0).
-/

namespace GoldbergRevisited

open Set


/-- the quarter-turn about the `z`-axis, `(x, y, z) ↦ (-y, x, z)` -/
def quarterTurnZ : Fin 3 → Fin 3 → ℝ := ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]

theorem quarterTurnZ_ortho : OrthoR quarterTurnZ := by
  simp only [OrthoR, quarterTurnZ]; norm_num

/-- the point reflection `z ↦ -z` -/
def negI : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]

theorem negI_ortho : OrthoR negI := by
  simp only [OrthoR, negI]; norm_num

/-! ## The square base: 6-V and 6-IV -/

/-- the square `[-1, 1]²` in the plane `z = 0`, corners in cyclic order -/
def sqB : Set Space := {!₂[1, 1, 0], !₂[-1, 1, 0], !₂[-1, -1, 0], !₂[1, -1, 0]}

theorem sqB_def : sqB = {!₂[1, 1, 0], !₂[-1, 1, 0], !₂[-1, -1, 0], !₂[1, -1, 0]} := rfl

theorem sqB_finite : sqB.Finite := by rw [sqB_def]; exact Set.toFinite _

theorem sqB_plane : ∀ b ∈ sqB, inner ℝ dz b = 0 := by
  intro b hb
  simp only [sqB_def, mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [dz, inner3]

theorem ez_ez : inner ℝ dz dz ≠ 0 := by simp [dz, inner3]

theorem dx_dx : inner ℝ dx dx ≠ 0 := by simp [dx, inner3]

/-- the half of 6-V: the part between `z = α x + β y` and `z = -α x - β y + 2 t` fills space -/
theorem g6V_core (α β t : ℝ) (h₁ : α + β ≤ t) (h₂ : α - β ≤ t) (h₃ : -α + β ≤ t) (h₄ : -α - β ≤ t) (ht : 0 < t) :
    FillsSpace (pr sqB dz 0 !₂[α, β, 0] (2 * t) !₂[-α, -β, 0]) := by
  refine pr_stack2_fillsSpace sqB_finite sqB_plane ez_ez (c₂ := 4 * t) (w₂ := !₂[α, β, 0]) ?_ ?_ ?_
    (isoR halfTurnZ halfTurnZ_ortho !₂[0, 0, 2 * t]) ?_
  · intro b hb
    simp only [sqB_def, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> linarith
  · intro b hb
    simp only [sqB_def, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> linarith
  · rw [sqB_def, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)]
    convert parallelepiped_fillsSpace !₂[1, 1, α + β] !₂[-2, 0, -2 * α] !₂[0, -2, -2 * β] !₂[0, 0, 4 * t]
      (by simp [rdet]; positivity) using 2
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dz] <;> ring)
  · have e : sqB = {!₂[-1, -1, 0], !₂[1, -1, 0], !₂[1, 1, 0], !₂[-1, 1, 0]} := by
      ext z; simp only [sqB_def, mem_insert_iff, mem_singleton_iff]; tauto
    conv_rhs => rw [e]
    rw [sqB_def, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith),
      pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith), image_hull]
    simp only [image_insert_eq, image_singleton]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dz, isoR_coord, halfTurnZ] <;> ring)

/-- the 6-IV piece: the part between `z = α x + β y` and `z = -β x + α y + t` fills space -/
theorem g6IV_core (α β t : ℝ) (h₁ : 2 * α ≤ t) (h₂ : -(2 * α) ≤ t) (h₃ : 2 * β ≤ t) (h₄ : -(2 * β) ≤ t)
    (ht : 0 < t) : FillsSpace (pr sqB dz 0 !₂[α, β, 0] t !₂[-β, α, 0]) := by
  refine pr_stack2_fillsSpace sqB_finite sqB_plane ez_ez (c₂ := 2 * t) (w₂ := !₂[-α, -β, 0]) ?_ ?_
    (g6V_core α β t (by linarith) (by linarith) (by linarith) (by linarith) ht)
    (isoR quarterTurnZ quarterTurnZ_ortho !₂[0, 0, t]) ?_
  · intro b hb
    simp only [sqB_def, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> linarith
  · intro b hb
    simp only [sqB_def, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> linarith
  · have e : sqB = {!₂[-1, 1, 0], !₂[-1, -1, 0], !₂[1, -1, 0], !₂[1, 1, 0]} := by
      ext z; simp only [sqB_def, mem_insert_iff, mem_singleton_iff]; tauto
    conv_rhs => rw [e]
    rw [sqB_def, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith),
      pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith), image_hull]
    simp only [image_insert_eq, image_singleton]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dz, isoR_coord, quarterTurnZ] <;> ring)

theorem g6V1_eq (α β t : ℝ) (h₁ : α + β ≤ t) (h₂ : α - β ≤ t) (h₃ : -α + β ≤ t) (h₄ : -α - β ≤ t) :
    goldberg6V1 α β t = pr sqB dz 0 !₂[α, β, 0] (2 * t) !₂[-α, -β, 0] := by
  rw [sqB_def, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
    (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith), goldberg6V1]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dz] <;> ring)

theorem g6IV1_eq (α β t : ℝ) (h₁ : 2 * α ≤ t) (h₂ : -(2 * α) ≤ t) (h₃ : 2 * β ≤ t) (h₄ : -(2 * β) ≤ t) :
    goldberg6IV1 α β t = pr sqB dz 0 !₂[α, β, 0] t !₂[-β, α, 0] := by
  rw [sqB_def, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
    (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith), goldberg6IV1]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dz] <;> ring)

/-- **every member of Goldberg's 6-V-1 fills space** (`t > |α| + |β|`) -/
theorem goldberg6V1_fillsSpace (α β t : ℝ) (ht : |α| + |β| < t) : FillsSpace (goldberg6V1 α β t) := by
  have a1 := le_abs_self α; have a2 := neg_abs_le α; have b1 := le_abs_self β; have b2 := neg_abs_le β
  rw [g6V1_eq α β t (by linarith) (by linarith) (by linarith) (by linarith)]
  exact g6V_core α β t (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem g6V0_eq (α β : ℝ) : goldberg6V0 α β = goldberg6V1 α β (α + β) := by
  rw [goldberg6V0, goldberg6V1]
  have e1 : (!₂[1, 1, -α - β + 2 * (α + β)] : Space) = !₂[1, 1, α + β] := pt3_eq rfl rfl (by ring)
  have e2 : (!₂[-1, 1, α - β + 2 * (α + β)] : Space) = !₂[-1, 1, 3 * α + β] := pt3_eq rfl rfl (by ring)
  have e3 : (!₂[-1, -1, α + β + 2 * (α + β)] : Space) = !₂[-1, -1, 3 * α + 3 * β] := pt3_eq rfl rfl (by ring)
  have e4 : (!₂[1, -1, -α + β + 2 * (α + β)] : Space) = !₂[1, -1, α + 3 * β] := pt3_eq rfl rfl (by ring)
  rw [e1, e2, e3, e4]
  congr 1
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- **every member of Goldberg's 6-V-0 fills space** (`α, β > 0`) -/
theorem goldberg6V0_fillsSpace (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : FillsSpace (goldberg6V0 α β) := by
  rw [g6V0_eq, g6V1_eq α β (α + β) (by linarith) (by linarith) (by linarith) (by linarith)]
  exact g6V_core α β (α + β) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- **every member of Goldberg's 6-IV-1 fills space** (`t > |α + β| + |α - β|`) -/
theorem goldberg6IV1_fillsSpace (α β t : ℝ) (ht : |α + β| + |α - β| < t) : FillsSpace (goldberg6IV1 α β t) := by
  have a1 := le_abs_self (α + β); have a2 := neg_abs_le (α + β)
  have b1 := le_abs_self (α - β); have b2 := neg_abs_le (α - β)
  rw [g6IV1_eq α β t (by linarith) (by linarith) (by linarith) (by linarith)]
  exact g6IV_core α β t (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem g6IV0_eq (α β : ℝ) : goldberg6IV0 α β = goldberg6IV1 α β (2 * α) := by
  rw [goldberg6IV0, goldberg6IV1]
  have e1 : (!₂[1, 1, α - β + 2 * α] : Space) = !₂[1, 1, 3 * α - β] := pt3_eq rfl rfl (by ring)
  have e2 : (!₂[-1, 1, α + β + 2 * α] : Space) = !₂[-1, 1, 3 * α + β] := pt3_eq rfl rfl (by ring)
  have e3 : (!₂[-1, -1, -α + β + 2 * α] : Space) = !₂[-1, -1, α + β] := pt3_eq rfl rfl (by ring)
  have e4 : (!₂[1, -1, -α - β + 2 * α] : Space) = !₂[1, -1, α - β] := pt3_eq rfl rfl (by ring)
  rw [e1, e2, e3, e4]
  congr 1
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- **every member of Goldberg's 6-IV-0 fills space** (`α > β > 0`) -/
theorem goldberg6IV0_fillsSpace (α β : ℝ) (hβ : 0 < β) (hαβ : β < α) : FillsSpace (goldberg6IV0 α β) := by
  rw [g6IV0_eq, g6IV1_eq α β (2 * α) (by linarith) (by linarith) (by linarith) (by linarith)]
  exact g6IV_core α β (2 * α) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-! ## The rhombic base: 6-II-1 -/

/-- the rhombus `(±p, 0)`, `(0, ±q)` in the plane `z = 0`, corners in cyclic order -/
def rhB (p q : ℝ) : Set Space := {!₂[-p, 0, 0], !₂[0, q, 0], !₂[p, 0, 0], !₂[0, -q, 0]}

theorem rhB_def (p q : ℝ) : rhB p q = {!₂[-p, 0, 0], !₂[0, q, 0], !₂[p, 0, 0], !₂[0, -q, 0]} := rfl

theorem rhB_finite (p q : ℝ) : (rhB p q).Finite := by rw [rhB_def]; exact Set.toFinite _

theorem rhB_plane (p q : ℝ) : ∀ b ∈ rhB p q, inner ℝ dz b = 0 := by
  intro b hb
  simp only [rhB_def, mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [dz, inner3]

theorem g6II1_eq (p q s h : ℝ) (hp : 0 < p) (hs : 0 < s) (hh : 2 * (s * p) ≤ h) :
    goldberg6II1 p q s h = pr (rhB p q) dz 0 !₂[s, 0, 0] h !₂[-s, 0, 0] := by
  have hsp : 0 < s * p := mul_pos hs hp
  rw [rhB_def, pr4_eq_hull (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)
    (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith), goldberg6II1]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dz] <;> ring)

/-- **every member of Goldberg's 6-II-1 fills space** (`p, q, s > 0`, `h > 2 s p`) -/
theorem goldberg6II1_fillsSpace (p q s h : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hh : 2 * (s * p) < h) :
    FillsSpace (goldberg6II1 p q s h) := by
  have hsp : 0 < s * p := mul_pos hs hp
  have h0 : 0 < h := by linarith
  rw [g6II1_eq p q s h hp hs hh.le]
  refine pr_stack2_fillsSpace (rhB_finite p q) (rhB_plane p q) ez_ez (c₂ := 2 * h) (w₂ := !₂[s, 0, 0]) ?_ ?_ ?_
    (isoR halfTurnZ halfTurnZ_ortho !₂[0, 0, h]) ?_
  · intro b hb
    simp only [rhB_def, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> nlinarith
  · intro b hb
    simp only [rhB_def, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> nlinarith
  · rw [rhB_def, pr4_eq_hull (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)
      (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)]
    convert parallelepiped_fillsSpace !₂[-p, 0, -(s * p)] !₂[p, q, s * p] !₂[p, -q, s * p] !₂[0, 0, 2 * h]
      (by
        have : rdet !₂[p, q, s * p] !₂[p, -q, s * p] !₂[0, 0, 2 * h] = -(4 * (p * q * h)) := by
          simp [rdet]; ring
        rw [this]; exact neg_ne_zero.mpr (by positivity)) using 2
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dz] <;> ring)
  · have e : rhB p q = {!₂[p, 0, 0], !₂[0, -q, 0], !₂[-p, 0, 0], !₂[0, q, 0]} := by
      ext z; simp only [rhB_def, mem_insert_iff, mem_singleton_iff]; tauto
    conv_rhs => rw [e]
    rw [rhB_def, pr4_eq_hull (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)
      (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith),
      pr4_eq_hull (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)
      (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith), image_hull]
    simp only [image_insert_eq, image_singleton]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dz, isoR_coord, halfTurnZ] <;> ring)

/-! ## The trapezoidal prism: 6-III-1 and 6-III-0 -/

/-- the rectangle `-m ≤ y ≤ m`, `0 ≤ z ≤ H` in the plane `x = 0`, corners in cyclic order -/
def reB (m H : ℝ) : Set Space := {!₂[0, m, 0], !₂[0, -m, 0], !₂[0, -m, H], !₂[0, m, H]}

theorem reB_def (m H : ℝ) : reB m H = {!₂[0, m, 0], !₂[0, -m, 0], !₂[0, -m, H], !₂[0, m, H]} := rfl

theorem reB_finite (m H : ℝ) : (reB m H).Finite := by rw [reB_def]; exact Set.toFinite _

theorem reB_plane (m H : ℝ) : ∀ b ∈ reB m H, inner ℝ dx b = 0 := by
  intro b hb
  simp only [reB_def, mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [dx, inner3]

section Trapezoid

variable (X x₀ H m : ℝ)

/-- the slope of the slanted faces of the trapezoidal prism -/
noncomputable def slc : ℝ := (X - x₀) / H

/-- the isosceles trapezoidal prism fills space -/
theorem g6III_prism (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) :
    FillsSpace (pr (reB m H) dx (-x₀) !₂[0, 0, -slc X x₀ H] x₀ !₂[0, 0, slc X x₀ H]) := by
  have hH' : H ≠ 0 := hH.ne'
  have hc : slc X x₀ H * H = X - x₀ := by rw [slc]; field_simp
  refine pr_stack2_fillsSpace (reB_finite m H) (reB_plane m H) dx_dx (c₂ := x₀ + 2 * X)
    (w₂ := !₂[0, 0, -slc X x₀ H]) ?_ ?_ ?_ (isoR negI negI_ortho !₂[x₀ + X, 0, H]) ?_
  · intro b hb
    simp only [reB_def, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> nlinarith
  · intro b hb
    simp only [reB_def, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> nlinarith
  · rw [reB_def, pr4_eq_hull (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)
      (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)]
    convert parallelepiped_fillsSpace !₂[-x₀, m, 0] !₂[0, -(2 * m), 0] !₂[x₀ - X, 0, H] !₂[2 * x₀ + 2 * X, 0, 0]
      (by
        have : rdet !₂[0, -(2 * m), 0] !₂[x₀ - X, 0, H] !₂[2 * x₀ + 2 * X, 0, 0] = -(4 * (m * H * (x₀ + X))) := by
          simp [rdet]; ring
        have hxX : 0 < x₀ + X := by linarith
        rw [this]; exact neg_ne_zero.mpr (by positivity)) using 2
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dx] <;> first | ring1 | linarith [hc])
  · have e : reB m H = {!₂[0, -m, H], !₂[0, m, H], !₂[0, m, 0], !₂[0, -m, 0]} := by
      ext z; simp only [reB_def, mem_insert_iff, mem_singleton_iff]; tauto
    conv_rhs => rw [e]
    rw [reB_def, pr4_eq_hull (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)
      (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith),
      pr4_eq_hull' (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith)
      (by simp [hgt, inner3]; nlinarith) (by simp [hgt, inner3]; nlinarith), image_hull]
    simp only [image_insert_eq, image_singleton]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dx, isoR_coord, negI] <;>
      first | ring1 | linarith [hc])

/-- the piece as a truncated prism: between the plane `x = k y` and the slanted face `x = x₀ + c z` -/
theorem g6III1_eq (k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) (hk : 0 ≤ k) (hkm : k * m ≤ x₀) :
    goldberg6III1 X x₀ H m k = pr (reB m H) dx 0 !₂[0, k, 0] x₀ !₂[0, 0, slc X x₀ H] := by
  have hc : slc X x₀ H * H = X - x₀ := by rw [slc]; field_simp
  have hkm0 : 0 ≤ k * m := mul_nonneg hk hm.le
  rw [reB_def, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
    (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith), goldberg6III1]
  congr 1
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [lift, hgt, inner3, dx] <;> first | ring1 | linarith [hc])

/-- the half of the trapezoidal prism between `x = k y` and `x = x₀ + c z` fills space -/
theorem g6III_half (k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) (hk : 0 ≤ k)
    (hkm : k * m ≤ x₀) : FillsSpace (pr (reB m H) dx 0 !₂[0, k, 0] x₀ !₂[0, 0, slc X x₀ H]) := by
  have hc : slc X x₀ H * H = X - x₀ := by rw [slc]; field_simp
  have hkm0 : 0 ≤ k * m := mul_nonneg hk hm.le
  set ρ := isoR halfTurnZ halfTurnZ_ortho !₂[0, 0, 0]
  have hρ : ρ '' pr (reB m H) dx (-x₀) !₂[0, 0, -slc X x₀ H] 0 !₂[0, k, 0] =
      pr (reB m H) dx 0 !₂[0, k, 0] x₀ !₂[0, 0, slc X x₀ H] := by
    have e : reB m H = {!₂[0, -m, 0], !₂[0, m, 0], !₂[0, m, H], !₂[0, -m, H]} := by
      ext z; simp only [reB_def, mem_insert_iff, mem_singleton_iff]; tauto
    conv_rhs => rw [e]
    rw [reB_def, pr4_eq_hull (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith),
      pr4_eq_hull' (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith)
      (by simp [hgt, inner3]; linarith) (by simp [hgt, inner3]; linarith), image_hull]
    simp only [image_insert_eq, image_singleton]
    congr 1
    repeat' first | apply insert_eq_of | apply singleton_eq_of
    all_goals (ext i; fin_cases i <;> simp [ρ, lift, hgt, inner3, dx, isoR_coord, halfTurnZ] <;>
      first | ring1 | linarith [hc])
  have hL : FillsSpace (pr (reB m H) dx (-x₀) !₂[0, 0, -slc X x₀ H] 0 !₂[0, k, 0]) := by
    refine pr_stack2_fillsSpace (reB_finite m H) (reB_plane m H) dx_dx (c₂ := x₀) (w₂ := !₂[0, 0, slc X x₀ H])
      ?_ ?_ (g6III_prism X x₀ H m hx hX hH hm) ρ hρ
    · intro b hb
      simp only [reB_def, mem_insert_iff, mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> linarith
    · intro b hb
      simp only [reB_def, mem_insert_iff, mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp [hgt, inner3] <;> linarith
  have := fillsSpace_image ρ hL
  rwa [hρ] at this

/-- **every member of Goldberg's 6-III-1 fills space** (`0 < x₀ < X`, `H, m > 0`, `0 ≤ k`, `k m < x₀`) -/
theorem goldberg6III1_fillsSpace (k : ℝ) (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) (hk : 0 ≤ k)
    (hkm : k * m < x₀) : FillsSpace (goldberg6III1 X x₀ H m k) := by
  rw [g6III1_eq X x₀ H m k hx hX hH hm hk hkm.le]
  exact g6III_half X x₀ H m k hx hX hH hm hk hkm.le

theorem g6III0_eq (hm : 0 < m) : goldberg6III0 X x₀ H m = goldberg6III1 X x₀ H m (x₀ / m) := by
  rw [goldberg6III0, goldberg6III1, div_mul_cancel₀ x₀ hm.ne']
  congr 1
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- **every member of Goldberg's 6-III-0 fills space** (`0 < x₀ < X`, `H, m > 0`) -/
theorem goldberg6III0_fillsSpace (hx : 0 < x₀) (hX : x₀ < X) (hH : 0 < H) (hm : 0 < m) :
    FillsSpace (goldberg6III0 X x₀ H m) := by
  have hk : 0 ≤ x₀ / m := div_nonneg hx.le hm.le
  have hkm : x₀ / m * m ≤ x₀ := (div_mul_cancel₀ x₀ hm.ne').le
  rw [g6III0_eq X x₀ H m hm, g6III1_eq X x₀ H m (x₀ / m) hx hX hH hm hk hkm]
  exact g6III_half X x₀ H m (x₀ / m) hx hX hH hm hk hkm

end Trapezoid

end GoldbergRevisited
