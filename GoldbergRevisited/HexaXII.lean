module

public import GoldbergRevisited.HexaCube
public import GoldbergRevisited.Statement
public import GoldbergRevisited.HexaIX  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-XII (truncated quadrilateral pyramid, 1/24 of the truncated octahedron): fills space

The truncated octahedron with vertices the permutations of `(0, ±1, ±2)`, exploded from its centre, one part per
vertex (M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §6 and table p. 101). The part of the
vertex `V = (0, 1, 2)`: the centre `0`, `V`, the centres `(0, 0, 2)`, `(±1, 1, 1)` of its three faces and the
midpoints `(±1/2, 1/2, 2)`, `(0, 3/2, 3/2)` of its three edges (the 1977 text names only the first five points;
with them the solid has 9 edges and volume 1, not 4/3: study finding 3).

Proof by the volume route. The 24 rotations of the cube carry the piece into the 24 sectors `rotR k '' W` of the
vertices `vtx k` (on the sector of `vtx k` the linear form `⟨vtx k, ·⟩` is the largest of the 24, `xii_sector`), so
two different copies meet in a plane. Every copy lies in the truncated octahedron `{|zᵢ| ≤ 2, Σ |zᵢ| ≤ 3}`, which lies
on its side of the bisecting plane of every non-zero vector of the body-centred cubic lattice spanned by `(4, 0, 0)`,
`(0, 4, 0)`, `(2, 2, 2)` (`xii_voronoi`). Six tetrahedra give volume `≥ 4/3`, so the 24 copies have volume
`≥ 32 =` the covolume, and `tiling_of_cells` gives the tiling.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

namespace XII

/-- the 24 rotations of the cube (signed permutation matrices of determinant 1) -/
def rotM : Fin 24 → Fin 3 → Fin 3 → ℝ := ![
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
  ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]],
  ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]],
  ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]],
  ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]],
  ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]],
  ![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]],
  ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]],
  ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]],
  ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]],
  ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]],
  ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]],
  ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]],
  ![![0, 1, 0], ![0, 0, -1], ![-1, 0, 0]],
  ![![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]],
  ![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]],
  ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]],
  ![![0, 0, 1], ![-1, 0, 0], ![0, -1, 0]],
  ![![0, 0, -1], ![1, 0, 0], ![0, -1, 0]],
  ![![0, 0, -1], ![-1, 0, 0], ![0, 1, 0]],
  ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]],
  ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]],
  ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]],
  ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]]

theorem rotM_ortho (k : Fin 24) : OrthoR (rotM k) := by
  fin_cases k <;> simp [OrthoR, rotM]

noncomputable def rotR (k : Fin 24) : Space ≃ᵃⁱ[ℝ] Space := isoR (rotM k) (rotM_ortho k) 0

/-- the vertex `rotM k (0, 1, 2)` of the truncated octahedron, as integers -/
def vz : Fin 24 → Fin 3 → ℤ := ![
  ![0, 1, 2],
  ![0, -1, -2],
  ![0, 1, -2],
  ![0, -1, 2],
  ![0, 2, -1],
  ![0, -2, 1],
  ![0, 2, 1],
  ![0, -2, -1],
  ![1, 0, -2],
  ![1, 0, 2],
  ![-1, 0, 2],
  ![-1, 0, -2],
  ![1, 2, 0],
  ![1, -2, 0],
  ![-1, 2, 0],
  ![-1, -2, 0],
  ![2, 0, 1],
  ![2, 0, -1],
  ![-2, 0, -1],
  ![-2, 0, 1],
  ![2, 1, 0],
  ![2, -1, 0],
  ![-2, 1, 0],
  ![-2, -1, 0]]

noncomputable def vtx (k : Fin 24) : Space := !₂[(vz k 0 : ℝ), vz k 1, vz k 2]

theorem vz_inj : Function.Injective vz := by decide

theorem vtx_ne {k k' : Fin 24} (h : k ≠ k') : vtx k' - vtx k ≠ 0 := by
  intro h0
  apply h
  apply vz_inj
  have e : ∀ i, vtx k' i = vtx k i := fun i => by
    have := congrArg (fun z : Space => z i) h0; simpa [sub_eq_zero] using this
  funext i
  have := e i
  fin_cases i <;> simpa [vtx] using this.symm

/-- the sector of `(0, 1, 2)`: `|z₀| ≤ z₁ ≤ z₂` -/
def W : Set Space := {z | z 0 ≤ z 1 ∧ -z 0 ≤ z 1 ∧ z 1 ≤ z 2}

set_option maxHeartbeats 4000000 in
/-- on the sector of `vtx k` the form `⟨vtx k, ·⟩` is the largest -/
theorem xii_sector (k m : Fin 24) {z : Space} (hz : z ∈ W) :
    inner ℝ (vtx m) (rotR k z) ≤ inner ℝ (vtx k) (rotR k z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  fin_cases k <;> fin_cases m <;> simp [rotR, isoR_coord, rotM, inner3, vtx, vz] <;> linarith

/-- the truncated octahedron `{|zᵢ| ≤ 2, Σ |zᵢ| ≤ 3}` -/
def TO : Set Space := {z | |z 0| ≤ 2 ∧ |z 1| ≤ 2 ∧ |z 2| ≤ 2 ∧ |z 0| + |z 1| + |z 2| ≤ 3}

theorem convex_TO : Convex ℝ TO := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x0, x1, x2, xs⟩ := hx
  obtain ⟨y0, y1, y2, ys⟩ := hy
  have e : ∀ i, |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := fun i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [e 0, mul_le_mul_of_nonneg_left x0 ha, mul_le_mul_of_nonneg_left y0 hb]
  · nlinarith [e 1, mul_le_mul_of_nonneg_left x1 ha, mul_le_mul_of_nonneg_left y1 hb]
  · nlinarith [e 2, mul_le_mul_of_nonneg_left x2 ha, mul_le_mul_of_nonneg_left y2 hb]
  · nlinarith [e 0, e 1, e 2, mul_le_mul_of_nonneg_left xs ha, mul_le_mul_of_nonneg_left ys hb]

theorem convex_W : Convex ℝ W := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x0, x1, x2⟩ := hx
  obtain ⟨y0, y1, y2⟩ := hy
  simp only [W, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left x0 ha, mul_le_mul_of_nonneg_left y0 hb,
    mul_le_mul_of_nonneg_left x1 ha, mul_le_mul_of_nonneg_left y1 hb,
    mul_le_mul_of_nonneg_left x2 ha, mul_le_mul_of_nonneg_left y2 hb]

theorem rot_TO (k : Fin 24) {z : Space} (hz : z ∈ TO) : rotR k z ∈ TO := by
  obtain ⟨h0, h1, h2, hs⟩ := hz
  fin_cases k <;> simp [TO, rotR, isoR_coord, rotM] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem neg_TO {z : Space} (hz : z ∈ TO) : -z ∈ TO := by
  simpa [TO] using hz

theorem piece_W : goldberg6XII ⊆ W := by
  apply convexHull_min _ convex_W
  intro v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [W] <;> norm_num

theorem piece_TO : goldberg6XII ⊆ TO := by
  apply convexHull_min _ convex_TO
  intro v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [TO, abs_of_nonneg, abs_of_nonpos] <;> norm_num

/-- the body-centred cubic lattice -/
noncomputable def bcc : Fin 3 → Space := ![!₂[4, 0, 0], !₂[0, 4, 0], !₂[2, 2, 2]]

theorem bcc_det : rdet (bcc 0) (bcc 1) (bcc 2) = 32 := by
  simp [rdet, bcc]; norm_num

theorem latR_bcc (x : Fin 3 → ℤ) : latR bcc x =
    !₂[2 * ((2 * x 0 + x 2 : ℤ) : ℝ), 2 * ((2 * x 1 + x 2 : ℤ) : ℝ), 2 * ((x 2 : ℤ) : ℝ)] := by
  ext i
  fin_cases i <;> simp [latR, bcc, Fin.sum_univ_three] <;> ring

theorem abs_le_sq_int (a : ℤ) : |(a : ℝ)| ≤ (a : ℝ) ^ 2 := by
  have : |a| ≤ a ^ 2 := by
    rcases eq_or_ne a 0 with h | h
    · simp [h]
    · have h1 := Int.one_le_abs h
      nlinarith [sq_abs a, abs_nonneg a]
  exact_mod_cast this

theorem one_le_abs_odd (a : ℤ) : 1 ≤ |((2 * a + 1 : ℤ) : ℝ)| := by
  have : 1 ≤ |2 * a + 1| := by
    rcases le_or_gt 0 a with h | h
    · rw [abs_of_pos (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  exact_mod_cast this

theorem mul_le_abs_mul (p z : ℝ) : p * z ≤ |p| * |z| := by
  rw [← abs_mul]; exact le_abs_self _

/-- the key inequality: `p z₀ + q z₁ + r z₂ ≤ p² + q² + r²` on the truncated octahedron, for integers `p, q, r` of
one parity -/
theorem vor_aux {z : Space} (hz : z ∈ TO) (x0 x1 x2 : ℤ) :
    ((2 * x0 + x2 : ℤ) : ℝ) * z 0 + ((2 * x1 + x2 : ℤ) : ℝ) * z 1 + ((x2 : ℤ) : ℝ) * z 2 ≤
      ((2 * x0 + x2 : ℤ) : ℝ) ^ 2 + ((2 * x1 + x2 : ℤ) : ℝ) ^ 2 + ((x2 : ℤ) : ℝ) ^ 2 := by
  obtain ⟨h0, h1, h2, hs⟩ := hz
  have m0 := mul_le_abs_mul ((2 * x0 + x2 : ℤ) : ℝ) (z 0)
  have m1 := mul_le_abs_mul ((2 * x1 + x2 : ℤ) : ℝ) (z 1)
  have m2 := mul_le_abs_mul ((x2 : ℤ) : ℝ) (z 2)
  have a0 := abs_nonneg (z 0); have a1 := abs_nonneg (z 1); have a2 := abs_nonneg (z 2)
  rcases Int.even_or_odd x2 with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- all three even: each term alone
    have e0 : (2 * x0 + x2 : ℤ) = 2 * (x0 + m) := by omega
    have e1 : (2 * x1 + x2 : ℤ) = 2 * (x1 + m) := by omega
    have e2 : (x2 : ℤ) = 2 * m := by omega
    rw [e0] at m0; rw [e1] at m1; rw [e2] at m2; rw [e0, e1, e2]
    push_cast at m0 m1 m2 ⊢
    have b0 := abs_le_sq_int (x0 + m); have b1 := abs_le_sq_int (x1 + m); have b2 := abs_le_sq_int m
    push_cast at b0 b1 b2
    rw [abs_mul, abs_two] at m0 m1 m2
    have n0 := abs_nonneg ((x0 : ℝ) + m); have n1 := abs_nonneg ((x1 : ℝ) + m); have n2 := abs_nonneg (m : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left h0 n0, mul_le_mul_of_nonneg_left h1 n1, mul_le_mul_of_nonneg_left h2 n2]
  · -- all three odd
    have e0 : (2 * x0 + x2 : ℤ) = 2 * (x0 + m) + 1 := by omega
    have e1 : (2 * x1 + x2 : ℤ) = 2 * (x1 + m) + 1 := by omega
    have e2 : (x2 : ℤ) = 2 * m + 1 := by omega
    have o0 := one_le_abs_odd (x0 + m); have o1 := one_le_abs_odd (x1 + m); have o2 := one_le_abs_odd m
    rw [e0] at m0; rw [e1] at m1; rw [e2] at m2; rw [e0, e1, e2]
    set P0 := ((2 * (x0 + m) + 1 : ℤ) : ℝ)
    set P1 := ((2 * (x1 + m) + 1 : ℤ) : ℝ)
    set P2 := ((2 * m + 1 : ℤ) : ℝ)
    have s0 := sq_abs P0; have s1 := sq_abs P1; have s2 := sq_abs P2
    nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr o0), mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr o1),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr o2), sq_nonneg (|P0| - 1), sq_nonneg (|P1| - 1),
      sq_nonneg (|P2| - 1)]

/-- the truncated octahedron lies on its side of the bisecting plane of every lattice vector -/
theorem xii_voronoi {z : Space} (hz : z ∈ TO) (x : Fin 3 → ℤ) :
    inner ℝ (latR bcc x) z ≤ inner ℝ (latR bcc x) (latR bcc x) / 2 := by
  have := vor_aux hz (x 0) (x 1) (x 2)
  rw [latR_bcc, inner3, inner3]
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
  nlinarith [this]

theorem latR_bcc_ne {x : Fin 3 → ℤ} (hx : x ≠ 0) : latR bcc x ≠ 0 := by
  intro h
  apply hx
  rw [latR_bcc] at h
  have h0 := congrArg (fun z : Space => z 0) h
  have h1 := congrArg (fun z : Space => z 1) h
  have h2 := congrArg (fun z : Space => z 2) h
  simp at h0 h1 h2
  have c2 : x 2 = 0 := by exact_mod_cast h2
  have c0 : x 0 = 0 := by
    have : ((2 * x 0 + x 2 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have : (2 * x 0 + x 2 : ℤ) = 0 := by exact_mod_cast this
    omega
  have c1 : x 1 = 0 := by
    have : ((2 * x 1 + x 2 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have : (2 * x 1 + x 2 : ℤ) = 0 := by exact_mod_cast this
    omega
  funext i; fin_cases i <;> simp [c0, c1, c2]

/-- six tetrahedra from the centre -/
noncomputable def T : Fin 6 → Set Space := ![
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[1 / 2, 1 / 2, 2], !₂[0, 1, 2]},
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, 2], !₂[0, 1, 2], !₂[-1 / 2, 1 / 2, 2]},
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 1, 1], !₂[1 / 2, 1 / 2, 2], !₂[0, 1, 2]},
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 1, 1], !₂[0, 1, 2], !₂[0, 3 / 2, 3 / 2]},
  convexHull ℝ {!₂[0, 0, 0], !₂[-1, 1, 1], !₂[-1 / 2, 1 / 2, 2], !₂[0, 1, 2]},
  convexHull ℝ {!₂[0, 0, 0], !₂[-1, 1, 1], !₂[0, 1, 2], !₂[0, 3 / 2, 3 / 2]}]

noncomputable def tv : Fin 6 → ℝ := ![1 / 6, 1 / 6, 1 / 4, 1 / 4, 1 / 4, 1 / 4]

theorem T_sub (i : Fin 6) : T i ⊆ goldberg6XII := by
  have hc : Convex ℝ goldberg6XII := convex_convexHull ℝ _
  have m : ∀ v ∈ ({!₂[0, 0, 0], !₂[0, 1, 2], !₂[0, 0, 2], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[1 / 2, 1 / 2, 2],
      !₂[-1 / 2, 1 / 2, 2], !₂[0, 3 / 2, 3 / 2]} : Set Space), v ∈ goldberg6XII := fun v hv => subset_convexHull ℝ _ hv
  fin_cases i <;> exact tet_sub hc (m _ (by simp)) (m _ (by simp)) (m _ (by simp)) (m _ (by simp))

theorem T_vol (i : Fin 6) : ENNReal.ofReal (tv i) ≤ volume (T i) := by
  fin_cases i <;> (refine le_trans (le_of_eq ?_) (volume_tet_ge _ _ _ _); congr 1; simp [tv, rdet]; norm_num)

theorem T_null4 {N : Space} (hN : N ≠ 0) {a b c d a' b' c' d' : Space}
    (h : inner ℝ N a ≤ 0 ∧ inner ℝ N b ≤ 0 ∧ inner ℝ N c ≤ 0 ∧ inner ℝ N d ≤ 0)
    (h' : 0 ≤ inner ℝ N a' ∧ 0 ≤ inner ℝ N b' ∧ 0 ≤ inner ℝ N c' ∧ 0 ≤ inner ℝ N d') :
    volume (convexHull ℝ {a, b, c, d} ∩ convexHull ℝ {a', b', c', d'}) = 0 := by
  apply hull_null hN (c := 0)
  · intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp only [h]
  · intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp only [h']

theorem T_pair (i j : Fin 6) (h : i ≠ j) : volume (T i ∩ T j) = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[1, 1, -1 / 2]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-1, 2, -1]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · exact absurd rfl h
  · refine T_null4 (N := !₂[1, 1, -1 / 2]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-1, 2, -1]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-1, 1, -1 / 2]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-1, 1, -1 / 2]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[1, 1, -1 / 2]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[1, 1, -1 / 2]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · exact absurd rfl h
  · refine T_null4 (N := !₂[-1, 2, -1]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-1, 2, -1]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-1, 2, -1]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-1, 2, -1]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · exact absurd rfl h
  · refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-1, 1, -1 / 2]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · exact absurd rfl h
  · refine T_null4 (N := !₂[1, 2, -1]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-1, 1, -1 / 2]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[-2, 0, 0]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · rw [inter_comm]; refine T_null4 (N := !₂[1, 2, -1]) (by intro h0; have := congrArg (fun z : Space => z 0) h0; have := congrArg (fun z : Space => z 1) h0; have := congrArg (fun z : Space => z 2) h0; simp_all) ?_ ?_ <;> simp [T, inner3] <;> norm_num
  · exact absurd rfl h

theorem volume_piece : ENNReal.ofReal (4 / 3) ≤ volume goldberg6XII := by
  have hU : volume (⋃ i, T i) = ∑ i, volume (T i) := by
    rw [measure_iUnion₀ (fun i j h => T_pair i j h) (fun i => by fin_cases i <;> exact tet_nullmeas _ _ _ _),
      tsum_fintype]
  calc ENNReal.ofReal (4 / 3) = ENNReal.ofReal (∑ i, tv i) := by
        congr 1; simp [Fin.sum_univ_succ, tv]; norm_num
    _ = ∑ i, ENNReal.ofReal (tv i) := ENNReal.ofReal_sum_of_nonneg (fun i _ => by fin_cases i <;> simp [tv] <;> norm_num)
    _ ≤ ∑ i, volume (T i) := Finset.sum_le_sum (fun i _ => T_vol i)
    _ = volume (⋃ i, T i) := hU.symm
    _ ≤ volume goldberg6XII := measure_mono (iUnion_subset T_sub)

theorem xii_tiling : IsTiling goldberg6XII (fun p : Fin 24 × (Fin 3 → ℤ) =>
    (rotR p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR bcc p.2))) := by
  refine tiling_of_cells (b := bcc) (by rw [bcc_det]; norm_num) (P := goldberg6XII)
    (by unfold goldberg6XII; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _) rotR
    ?_ ?_
  · intro k k' x hne
    by_cases hx : x = 0
    · subst hx
      have hk : k ≠ k' := fun h => hne ⟨h, rfl⟩
      have e0 : (0 : Space) +ᵥ (rotR k' '' goldberg6XII) = rotR k' '' goldberg6XII := by
        ext z; simp [Set.mem_vadd_set]
      rw [latR_zero, e0]
      refine null_of_sides (vtx_ne hk) (c := 0) ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        rw [inner_sub_left]; linarith [xii_sector k k' (piece_W hw)]
      · rintro _ ⟨w, hw, rfl⟩
        rw [inner_sub_left]; linarith [xii_sector k' k (piece_W hw)]
    · refine null_of_sides (latR_bcc_ne hx) (c := inner ℝ (latR bcc x) (latR bcc x) / 2) ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact xii_voronoi (rot_TO k (piece_TO hw)) x
      · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have := xii_voronoi (neg_TO (rot_TO k' (piece_TO hw))) x
        rw [inner_neg_right] at this
        beta_reduce
        rw [vadd_eq_add, inner_add_right]
        linarith
  · rw [bcc_det, Finset.sum_congr rfl (fun k _ => volume_isometry_image (rotR k) goldberg6XII)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    calc ENNReal.ofReal |32| = (24 : ℕ) • ENNReal.ofReal (4 / 3) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ (24 : ℕ) • volume goldberg6XII := by gcongr; exact volume_piece

end XII

/-- **6-XII fills space** -/
theorem goldberg6XII_fillsSpace : FillsSpace goldberg6XII := ⟨_, _, XII.xii_tiling⟩

end GoldbergRevisited
