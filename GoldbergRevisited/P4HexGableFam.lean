module

public import GoldbergRevisited.P4GableFam
public import GoldbergRevisited.Statement
public import GoldbergRevisited.P4Join23iFam  -- lane import (scripts/chain_tail.py)

@[expose] public section

/-!
# 8-I, the prisms over the hexagons of the first family: every member, right or inclined, fills space

A hexagon of the first family has two opposite sides parallel and equal (Reinhardt's type 1: `B + C + D = 2π`, `a = d`).
Those two sides span a parallelogram, and the hexagon is the parallelogram with a triangle on each of its other two
sides. An affine map of the plane takes the parallelogram to the unit square, so every such hexagon is the image of
the gabled square `0 ≤ u ≤ 1`, `-e2 T_q(u) ≤ v ≤ 1 + e1 T_p(u)` (`T_p` the tent of period 1 with apex over `p` and
height 1; apices `(p, 1 + e1)` and `(q, -e2)`, `0 < p, q < 1`, `e1, e2 > 0`), and every prism over it, right or
inclined, is the image `A '' hexGableFam p q e1 e2` of the prism of height 1 over the gabled square under an invertible
linear map `A` of space (a translation apart).

In coordinates `(u, v, w)` with `x = A (u, v, w)` the proof follows the structure of the tiling, as for 8-VI
(`P4GableFam.lean`), and lists no neighbours:

* the translates by `A (i, 0, j)` fill the wall `-e2 T_q(u) ≤ v ≤ 1 + e1 T_p(u)` (`hg_S_tile`: the floors of `u`, `w`);
* the half-turn `hgH1` about the line through `A (p/2, 1 + e1/2, 0)` along the lateral edge `A (0, 0, 1)` maps `(u, v)`
  to `(p - u, 2 + e1 - v)` and exchanges the two sides of the upper zigzag; the half-turn `hgH2` about the line through
  `A (q/2, -e2/2, 0)` along `A (0, 0, 1)` maps `(u, v)` to `(q - u, -e2 - v)` and exchanges the two sides of the lower
  zigzag. Both are isometries for every `A` (reflections in a line). They need not keep `w`: each overturned wall is cut
  into prisms by its own family of parallel planes;
* `hgRho = hgH1 * hgH2` raises `v` by `2 + e1 + e2`; the walls are the images of the wall under `hgRho ^ k` and
  `hgRho ^ k * hgH1`. A point is placed by an integer ceiling along `v` and then by the side of the two zigzags it lies
  on (`hg_cover`); two walls with a common interior point are the same wall (`hg_slab_unique`); a bounded set meets
  finitely many walls and finitely many pieces of each (`hg_locfin`).

The slopes of the gables are kept as separate numbers `s1 p = s2 (1 - p) = e1`, `t1 q = t2 (1 - q) = e2` (`HgPar`), so
that every inequality is a polynomial one.
-/

namespace GoldbergRevisited

open Set

/-- the roof of period 1 with slopes `s1` (up) and `s2` (down): `min (s1 u) (s2 (1 - u))` on `[0, 1]` -/
noncomputable def hgRoof (s1 s2 u : ℝ) : ℝ := min (s1 * Int.fract u) (s2 * (1 - Int.fract u))

theorem hgRoof_nonneg {s1 s2 : ℝ} (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (u : ℝ) : 0 ≤ hgRoof s1 s2 u := by
  have h0 := Int.fract_nonneg u
  have h1 := (Int.fract_lt_one u).le
  exact le_min (mul_nonneg hs1 h0) (mul_nonneg hs2 (by linarith))

theorem hgRoof_le {s1 s2 p e : ℝ} (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (h1 : s1 * p = e) (h2 : s2 * (1 - p) = e) (u : ℝ) :
    hgRoof s1 s2 u ≤ e := by
  unfold hgRoof
  rcases le_total (Int.fract u) p with h | h
  · exact (min_le_left _ _).trans (by rw [← h1]; exact mul_le_mul_of_nonneg_left h hs1)
  · exact (min_le_right _ _).trans (by rw [← h2]; exact mul_le_mul_of_nonneg_left (by linarith) hs2)

theorem hgRoof_int_add (s1 s2 : ℝ) (n : ℤ) (u : ℝ) : hgRoof s1 s2 (n + u) = hgRoof s1 s2 u := by simp [hgRoof]

/-- the roof is symmetric in the middle of each of its sides: the half-turn about the middle of a side keeps the zigzag -/
theorem hgRoof_sub {s1 s2 p e : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (h1 : s1 * p = e)
    (h2 : s2 * (1 - p) = e) (u : ℝ) : hgRoof s1 s2 (p - u) = e - hgRoof s1 s2 u := by
  unfold hgRoof
  have f0 := Int.fract_nonneg u
  have f1 := Int.fract_lt_one u
  have hfl := Int.floor_add_fract u
  rcases le_or_gt (Int.fract u) p with h | h
  · have hf : Int.fract (p - u) = p - Int.fract u := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, -⌊u⌋, ?_⟩
      push_cast; linarith
    have a1 := mul_le_mul_of_nonneg_left h hs1
    have a2 := mul_nonneg hs1 f0
    have a3 := mul_nonneg hs2 f0
    rw [hf, min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    linear_combination h1
  · have hf : Int.fract (p - u) = 1 + p - Int.fract u := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, -⌊u⌋ - 1, ?_⟩
      push_cast; linarith
    have a1 := mul_le_mul_of_nonneg_left h.le hs1
    have a2 := mul_le_mul_of_nonneg_left h.le hs2
    have a3 := mul_le_mul_of_nonneg_left f1.le hs1
    have a4 := mul_le_mul_of_nonneg_left f1.le hs2
    rw [hf, min_eq_right (by nlinarith), min_eq_right (by nlinarith)]
    linear_combination h2

theorem hgRoof_of_mem {s1 s2 : ℝ} (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    hgRoof s1 s2 u = min (s1 * u) (s2 * (1 - u)) := by
  rcases h1.lt_or_eq with h | h
  · rw [hgRoof, Int.fract_eq_self.2 ⟨h0, h⟩]
  · subst h
    have e : Int.fract (1 : ℝ) = 0 := by simp
    rw [hgRoof, e]
    simp only [mul_zero, sub_zero, mul_one, sub_self]
    rw [min_eq_left hs2, min_eq_right hs1]

/-- the parameters: apex positions `p`, `q`, gable heights `e1`, `e2`, and the slopes of the four gable sides -/
structure HgPar (p q e1 e2 s1 s2 t1 t2 : ℝ) : Prop where
  hp0 : 0 < p
  hp1 : p < 1
  hq0 : 0 < q
  hq1 : q < 1
  he1 : 0 < e1
  he2 : 0 < e2
  hs1 : 0 ≤ s1
  hs2 : 0 ≤ s2
  ht1 : 0 ≤ t1
  ht2 : 0 ≤ t2
  h1 : s1 * p = e1
  h2 : s2 * (1 - p) = e1
  h3 : t1 * q = e2
  h4 : t2 * (1 - q) = e2

theorem hgPar_mk {p q e1 e2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (he1 : 0 < e1) (he2 : 0 < e2) :
    HgPar p q e1 e2 (e1 / p) (e1 / (1 - p)) (e2 / q) (e2 / (1 - q)) := by
  have hp' : 0 < 1 - p := by linarith
  have hq' : 0 < 1 - q := by linarith
  exact ⟨hp0, hp1, hq0, hq1, he1, he2, (div_pos he1 hp0).le, (div_pos he1 hp').le, (div_pos he2 hq0).le,
    (div_pos he2 hq').le, div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp'.ne', div_mul_cancel₀ _ hq0.ne',
    div_mul_cancel₀ _ hq'.ne'⟩

/-- the wall in lattice coordinates -/
def hgInS (s1 s2 t1 t2 : ℝ) (y : Space) : Prop :=
  -hgRoof t1 t2 (y 0) ≤ y 1 ∧ y 1 ≤ 1 + hgRoof s1 s2 (y 0)

/-- the piece in lattice coordinates -/
def hgInQ (s1 s2 t1 t2 : ℝ) (y : Space) : Prop :=
  0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 2 ∧ y 2 ≤ 1 ∧ hgInS s1 s2 t1 t2 y

/-- the piece by its eight face planes -/
def hgInK (s1 s2 t1 t2 : ℝ) (y : Space) : Prop :=
  0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 2 ∧ y 2 ≤ 1 ∧ y 1 ≤ 1 + s1 * y 0 ∧ y 1 ≤ 1 + s2 * (1 - y 0) ∧
    -(t1 * y 0) ≤ y 1 ∧ -(t2 * (1 - y 0)) ≤ y 1

theorem hgInQ_iff_inK {s1 s2 t1 t2 : ℝ} (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (y : Space) :
    hgInQ s1 s2 t1 t2 y ↔ hgInK s1 s2 t1 t2 y := by
  constructor
  · rintro ⟨a, b, c, d, hB, hT⟩
    rw [hgRoof_of_mem hs1 hs2 a b] at hT
    rw [hgRoof_of_mem ht1 ht2 a b] at hB
    have u1 := min_le_left (s1 * y 0) (s2 * (1 - y 0))
    have u2 := min_le_right (s1 * y 0) (s2 * (1 - y 0))
    have b1 := min_le_left (t1 * y 0) (t2 * (1 - y 0))
    have b2 := min_le_right (t1 * y 0) (t2 * (1 - y 0))
    exact ⟨a, b, c, d, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d, u1, u2, b1, b2⟩
    refine ⟨a, b, c, d, ?_, ?_⟩
    · rw [hgRoof_of_mem ht1 ht2 a b]
      rcases le_total (t1 * y 0) (t2 * (1 - y 0)) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · rw [hgRoof_of_mem hs1 hs2 a b]
      rcases le_total (s1 * y 0) (s2 * (1 - y 0)) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith

theorem hgInK_convex (s1 s2 t1 t2 : ℝ) : Convex ℝ {y : Space | hgInK s1 s2 t1 t2 y} := by
  rintro x ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ y ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ a b ha hb hab
  simp only [mem_ofPred_eq, hgInK, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ha x1, mul_nonneg hb y1]
  · nlinarith [mul_le_mul_of_nonneg_left x2 ha, mul_le_mul_of_nonneg_left y2 hb]
  · nlinarith [mul_nonneg ha x3, mul_nonneg hb y3]
  · nlinarith [mul_le_mul_of_nonneg_left x4 ha, mul_le_mul_of_nonneg_left y4 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x5 ha, mul_le_mul_of_nonneg_left y5 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x6 ha, mul_le_mul_of_nonneg_left y6 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x7 ha, mul_le_mul_of_nonneg_left y7 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x8 ha, mul_le_mul_of_nonneg_left y8 hb]

theorem hg_pt (p q e1 e2 : ℝ) {v : Space}
    (hv : v ∈ ({!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0], !₂[p, 1 + e1, 0], !₂[q, -e2, 0], !₂[0, 0, 1], !₂[1, 0, 1], !₂[0, 1, 1], !₂[1, 1, 1], !₂[p, 1 + e1, 1], !₂[q, -e2, 1]} : Set Space)) :
    v ∈ Octahedra.hexGableFam p q e1 e2 :=
  subset_convexHull ℝ _ hv

section Hull

variable {p q e1 e2 s1 s2 t1 t2 : ℝ}

/-- a point of the upper zigzag over `u`, at the level `w` -/
theorem hg_top (P : HgPar p q e1 e2 s1 s2 t1 t2) (u w : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ s, 1 ≤ s ∧ (1 + s1 * u ≤ s ∨ 1 + s2 * (1 - u) ≤ s) ∧ !₂[u, s, w] ∈ Octahedra.hexGableFam p q e1 e2 := by
  have hH : Convex ℝ (Octahedra.hexGableFam p q e1 e2) := convex_convexHull ℝ _
  have hp' : 0 < 1 - p := by linarith [P.hp1]
  rcases le_total u p with h | h
  · obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * p = u := ⟨u / p, div_mul_cancel₀ _ P.hp0.ne'⟩
    have τ0 : 0 ≤ τ := by
      by_contra hn; rw [not_le] at hn
      nlinarith [mul_pos_of_neg_of_neg hn (by linarith [P.hp0] : -p < 0)]
    have τ1 : τ ≤ 1 := by
      by_contra hn; rw [not_le] at hn
      nlinarith [mul_pos (by linarith : 0 < τ - 1) P.hp0]
    refine ⟨1 + s1 * u, by nlinarith [mul_nonneg P.hs1 hu0], Or.inl le_rfl, ?_⟩
    have A0 : !₂[u, 1 + s1 * u, 0] ∈ Octahedra.hexGableFam p q e1 e2 :=
      gf_seg hH (hg_pt p q e1 e2 (v := !₂[0, 1, 0]) (by simp)) (hg_pt p q e1 e2 (v := !₂[p, 1 + e1, 0]) (by simp)) τ τ0 τ1 _
        (by
          intro i; fin_cases i
          · simp; linarith
          · simp; linear_combination τ * P.h1 - s1 * hτ
          · simp)
    have A1 : !₂[u, 1 + s1 * u, 1] ∈ Octahedra.hexGableFam p q e1 e2 :=
      gf_seg hH (hg_pt p q e1 e2 (v := !₂[0, 1, 1]) (by simp)) (hg_pt p q e1 e2 (v := !₂[p, 1 + e1, 1]) (by simp)) τ τ0 τ1 _
        (by
          intro i; fin_cases i
          · simp; linarith
          · simp; linear_combination τ * P.h1 - s1 * hτ
          · simp)
    exact gf_seg hH A0 A1 w hw0 hw1 _ (by intro i; fin_cases i <;> simp <;> ring)
  · obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * (1 - p) = 1 - u := ⟨(1 - u) / (1 - p), div_mul_cancel₀ _ hp'.ne'⟩
    have τ0 : 0 ≤ τ := by
      by_contra hn; rw [not_le] at hn
      nlinarith [mul_pos_of_neg_of_neg hn (by linarith : -(1 - p) < 0)]
    have τ1 : τ ≤ 1 := by
      by_contra hn; rw [not_le] at hn
      nlinarith [mul_pos (by linarith : 0 < τ - 1) hp']
    refine ⟨1 + s2 * (1 - u), by nlinarith [mul_nonneg P.hs2 (by linarith : (0 : ℝ) ≤ 1 - u)], Or.inr le_rfl, ?_⟩
    have A0 : !₂[u, 1 + s2 * (1 - u), 0] ∈ Octahedra.hexGableFam p q e1 e2 :=
      gf_seg hH (hg_pt p q e1 e2 (v := !₂[1, 1, 0]) (by simp)) (hg_pt p q e1 e2 (v := !₂[p, 1 + e1, 0]) (by simp)) τ τ0 τ1 _
        (by
          intro i; fin_cases i
          · simp; linarith
          · simp; linear_combination τ * P.h2 - s2 * hτ
          · simp)
    have A1 : !₂[u, 1 + s2 * (1 - u), 1] ∈ Octahedra.hexGableFam p q e1 e2 :=
      gf_seg hH (hg_pt p q e1 e2 (v := !₂[1, 1, 1]) (by simp)) (hg_pt p q e1 e2 (v := !₂[p, 1 + e1, 1]) (by simp)) τ τ0 τ1 _
        (by
          intro i; fin_cases i
          · simp; linarith
          · simp; linear_combination τ * P.h2 - s2 * hτ
          · simp)
    exact gf_seg hH A0 A1 w hw0 hw1 _ (by intro i; fin_cases i <;> simp <;> ring)

/-- a point of the lower zigzag under `u`, at the level `w` -/
theorem hg_bot (P : HgPar p q e1 e2 s1 s2 t1 t2) (u w : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ r, r ≤ 0 ∧ (r ≤ -(t1 * u) ∨ r ≤ -(t2 * (1 - u))) ∧ !₂[u, r, w] ∈ Octahedra.hexGableFam p q e1 e2 := by
  have hH : Convex ℝ (Octahedra.hexGableFam p q e1 e2) := convex_convexHull ℝ _
  have hq' : 0 < 1 - q := by linarith [P.hq1]
  rcases le_total u q with h | h
  · obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * q = u := ⟨u / q, div_mul_cancel₀ _ P.hq0.ne'⟩
    have τ0 : 0 ≤ τ := by
      by_contra hn; rw [not_le] at hn
      nlinarith [mul_pos_of_neg_of_neg hn (by linarith [P.hq0] : -q < 0)]
    have τ1 : τ ≤ 1 := by
      by_contra hn; rw [not_le] at hn
      nlinarith [mul_pos (by linarith : 0 < τ - 1) P.hq0]
    refine ⟨-(t1 * u), by nlinarith [mul_nonneg P.ht1 hu0], Or.inl le_rfl, ?_⟩
    have A0 : !₂[u, -(t1 * u), 0] ∈ Octahedra.hexGableFam p q e1 e2 :=
      gf_seg hH (hg_pt p q e1 e2 (v := !₂[0, 0, 0]) (by simp)) (hg_pt p q e1 e2 (v := !₂[q, -e2, 0]) (by simp)) τ τ0 τ1 _
        (by
          intro i; fin_cases i
          · simp; linarith
          · simp; linear_combination τ * P.h3 - t1 * hτ
          · simp)
    have A1 : !₂[u, -(t1 * u), 1] ∈ Octahedra.hexGableFam p q e1 e2 :=
      gf_seg hH (hg_pt p q e1 e2 (v := !₂[0, 0, 1]) (by simp)) (hg_pt p q e1 e2 (v := !₂[q, -e2, 1]) (by simp)) τ τ0 τ1 _
        (by
          intro i; fin_cases i
          · simp; linarith
          · simp; linear_combination τ * P.h3 - t1 * hτ
          · simp)
    exact gf_seg hH A0 A1 w hw0 hw1 _ (by intro i; fin_cases i <;> simp <;> ring)
  · obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * (1 - q) = 1 - u := ⟨(1 - u) / (1 - q), div_mul_cancel₀ _ hq'.ne'⟩
    have τ0 : 0 ≤ τ := by
      by_contra hn; rw [not_le] at hn
      nlinarith [mul_pos_of_neg_of_neg hn (by linarith : -(1 - q) < 0)]
    have τ1 : τ ≤ 1 := by
      by_contra hn; rw [not_le] at hn
      nlinarith [mul_pos (by linarith : 0 < τ - 1) hq']
    refine ⟨-(t2 * (1 - u)), by nlinarith [mul_nonneg P.ht2 (by linarith : (0 : ℝ) ≤ 1 - u)], Or.inr le_rfl, ?_⟩
    have A0 : !₂[u, -(t2 * (1 - u)), 0] ∈ Octahedra.hexGableFam p q e1 e2 :=
      gf_seg hH (hg_pt p q e1 e2 (v := !₂[1, 0, 0]) (by simp)) (hg_pt p q e1 e2 (v := !₂[q, -e2, 0]) (by simp)) τ τ0 τ1 _
        (by
          intro i; fin_cases i
          · simp; linarith
          · simp; linear_combination τ * P.h4 - t2 * hτ
          · simp)
    have A1 : !₂[u, -(t2 * (1 - u)), 1] ∈ Octahedra.hexGableFam p q e1 e2 :=
      gf_seg hH (hg_pt p q e1 e2 (v := !₂[1, 0, 1]) (by simp)) (hg_pt p q e1 e2 (v := !₂[q, -e2, 1]) (by simp)) τ τ0 τ1 _
        (by
          intro i; fin_cases i
          · simp; linarith
          · simp; linear_combination τ * P.h4 - t2 * hτ
          · simp)
    exact gf_seg hH A0 A1 w hw0 hw1 _ (by intro i; fin_cases i <;> simp <;> ring)

set_option maxHeartbeats 4000000 in
/-- the hull of the twelve corners is the solid cut out by the eight face planes -/
theorem hexGableFam_eq (P : HgPar p q e1 e2 s1 s2 t1 t2) :
    Octahedra.hexGableFam p q e1 e2 = {y : Space | hgInQ s1 s2 t1 t2 y} := by
  have hK : {y : Space | hgInQ s1 s2 t1 t2 y} = {y : Space | hgInK s1 s2 t1 t2 y} := by
    ext y; exact hgInQ_iff_inK P.hs1 P.hs2 P.ht1 P.ht2 y
  rw [hK]
  obtain ⟨hp0, hp1, hq0, hq1, he1, he2, hs1, hs2, ht1, ht2, h1, h2, h3, h4⟩ := P
  have hp' : 0 ≤ 1 - p := by linarith
  have hq' : 0 ≤ 1 - q := by linarith
  apply Subset.antisymm
  · refine convexHull_min ?_ (hgInK_convex s1 s2 t1 t2)
    intro v hv
    simp only [Octahedra.hexGableFam, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [mem_ofPred_eq, hgInK]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> norm_num <;>
      linarith [mul_nonneg hs1 hp0.le, mul_nonneg hs1 hp', mul_nonneg hs1 hq0.le, mul_nonneg hs1 hq',
        mul_nonneg hs2 hp0.le, mul_nonneg hs2 hp', mul_nonneg hs2 hq0.le, mul_nonneg hs2 hq',
        mul_nonneg ht1 hp0.le, mul_nonneg ht1 hp', mul_nonneg ht1 hq0.le, mul_nonneg ht1 hq',
        mul_nonneg ht2 hp0.le, mul_nonneg ht2 hp', mul_nonneg ht2 hq0.le, mul_nonneg ht2 hq']
  · rintro y ⟨a, b, c, d, u1, u2, b1, b2⟩
    have P : HgPar p q e1 e2 s1 s2 t1 t2 := ⟨hp0, hp1, hq0, hq1, he1, he2, hs1, hs2, ht1, ht2, h1, h2, h3, h4⟩
    obtain ⟨s, hs1', hs, hsm⟩ := hg_top P (y 0) (y 2) a b c d
    obtain ⟨r, hr0, hr, hrm⟩ := hg_bot P (y 0) (y 2) a b c d
    have hys : y 1 ≤ s := by rcases hs with h | h <;> linarith
    have hyr : r ≤ y 1 := by rcases hr with h | h <;> linarith
    have hsr : 0 < s - r := by linarith
    have ht : (y 1 - r) / (s - r) * (s - r) = y 1 - r := div_mul_cancel₀ _ hsr.ne'
    refine gf_seg (convex_convexHull ℝ _) hrm hsm ((y 1 - r) / (s - r)) (div_nonneg (by linarith) hsr.le)
      ((div_le_one hsr).2 (by linarith)) y ?_
    intro i; fin_cases i
    · simp; ring
    · simp; linear_combination -ht
    · simp; ring

end Hull

section Motions

variable (A : Space ≃L[ℝ] Space) (p q e1 e2 : ℝ) {s1 s2 t1 t2 : ℝ}

theorem hg_memQ {p q e1 e2 : ℝ} (P : HgPar p q e1 e2 s1 s2 t1 t2) (x : Space) :
    x ∈ A '' Octahedra.hexGableFam p q e1 e2 ↔ hgInQ s1 s2 t1 t2 (A.symm x) := by
  rw [hexGableFam_eq P]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨A.symm x, h, A.apply_symm_apply x⟩

/-- the translation by `A (i, 0, j)` -/
noncomputable def hgTr (i j : ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (A !₂[(i : ℝ), 0, (j : ℝ)])

theorem hgTr_co (i j : ℤ) (x : Space) : A.symm (hgTr A i j x) = !₂[(i : ℝ), 0, (j : ℝ)] + A.symm x := by
  simp [hgTr]

/-- the half-turn about the lateral line through the middle of a side of the upper zigzag -/
noncomputable def hgH1 : Space ≃ᵃⁱ[ℝ] Space := gfTurn (A !₂[p / 2, 1 + e1 / 2, 0]) (A !₂[0, 0, 1])

/-- the half-turn about the lateral line through the middle of a side of the lower zigzag -/
noncomputable def hgH2 : Space ≃ᵃⁱ[ℝ] Space := gfTurn (A !₂[q / 2, -(e2 / 2), 0]) (A !₂[0, 0, 1])

theorem hgH1_co0 (x : Space) : (A.symm (hgH1 A p e1 x)) 0 = p - (A.symm x) 0 := by
  obtain ⟨r, hr⟩ := gfTurn_co A !₂[p / 2, 1 + e1 / 2, 0] !₂[0, 0, 1] x
  rw [hgH1, hr]; simp; ring

theorem hgH1_co1 (x : Space) : (A.symm (hgH1 A p e1 x)) 1 = 2 + e1 - (A.symm x) 1 := by
  obtain ⟨r, hr⟩ := gfTurn_co A !₂[p / 2, 1 + e1 / 2, 0] !₂[0, 0, 1] x
  rw [hgH1, hr]; simp; ring

theorem hgH2_co0 (x : Space) : (A.symm (hgH2 A q e2 x)) 0 = q - (A.symm x) 0 := by
  obtain ⟨r, hr⟩ := gfTurn_co A !₂[q / 2, -(e2 / 2), 0] !₂[0, 0, 1] x
  rw [hgH2, hr]; simp; ring

theorem hgH2_co1 (x : Space) : (A.symm (hgH2 A q e2 x)) 1 = -e2 - (A.symm x) 1 := by
  obtain ⟨r, hr⟩ := gfTurn_co A !₂[q / 2, -(e2 / 2), 0] !₂[0, 0, 1] x
  rw [hgH2, hr]; simp; ring

theorem hgH1_invol (x : Space) : hgH1 A p e1 (hgH1 A p e1 x) = x := gfTurn_invol _ _ x

theorem hgH2_invol (x : Space) : hgH2 A q e2 (hgH2 A q e2 x) = x := gfTurn_invol _ _ x

/-- the motion that carries each wall onto the next wall but one -/
noncomputable def hgRho : Space ≃ᵃⁱ[ℝ] Space := hgH1 A p e1 * hgH2 A q e2

theorem hgRho_apply (x : Space) : hgRho A p q e1 e2 x = hgH1 A p e1 (hgH2 A q e2 x) := rfl

theorem hgRho_co1 (x : Space) : (A.symm (hgRho A p q e1 e2 x)) 1 = (A.symm x) 1 + (2 + e1 + e2) := by
  rw [hgRho_apply, hgH1_co1, hgH2_co1]; ring

theorem hgPow_co1 (k : ℤ) :
    ∀ x : Space, (A.symm ((hgRho A p q e1 e2 ^ k) x)) 1 = (A.symm x) 1 + k * (2 + e1 + e2) := by
  refine Int.induction_on k ?_ ?_ ?_
  · intro x; simp
  · intro n ih x
    rw [zpow_add_one, AffineIsometryEquiv.coe_mul, Function.comp_apply, ih, hgRho_co1]
    push_cast; ring
  · intro n ih x
    rw [zpow_sub_one, AffineIsometryEquiv.coe_mul, Function.comp_apply, ih]
    have h1 := hgRho_co1 A p q e1 e2 ((hgRho A p q e1 e2)⁻¹ x)
    have h2 : hgRho A p q e1 e2 ((hgRho A p q e1 e2)⁻¹ x) = x := by
      rw [AffineIsometryEquiv.coe_inv]; exact (hgRho A p q e1 e2).apply_symm_apply x
    rw [h2] at h1
    push_cast; linarith

/-- the motion of the wall `(k, ε)` -/
noncomputable def hgSlab (I : ℤ × Bool) : Space ≃ᵃⁱ[ℝ] Space :=
  hgRho A p q e1 e2 ^ I.1 * (if I.2 then hgH1 A p e1 else 1)

theorem hgSlab_false (k : ℤ) (z : Space) : hgSlab A p q e1 e2 (k, false) z = (hgRho A p q e1 e2 ^ k) z := by
  simp [hgSlab]

theorem hgSlab_true (k : ℤ) (z : Space) :
    hgSlab A p q e1 e2 (k, true) z = (hgRho A p q e1 e2 ^ k) (hgH1 A p e1 z) := by
  simp [hgSlab, AffineIsometryEquiv.coe_mul]

/-- the motions of the tiling: wall `(k, ε)`, translate `(i, j)` -/
noncomputable def hgMove (I : (ℤ × Bool) × (ℤ × ℤ)) : Space ≃ᵃⁱ[ℝ] Space :=
  hgSlab A p q e1 e2 I.1 * hgTr A I.2.1 I.2.2

theorem hgMove_apply (I : (ℤ × Bool) × (ℤ × ℤ)) (y : Space) :
    hgMove A p q e1 e2 I y = hgSlab A p q e1 e2 I.1 (hgTr A I.2.1 I.2.2 y) := rfl

variable {p q e1 e2}

/-- the coordinate `v` over a wall runs from `-e2` to `1 + e1` -/
theorem hgInS_range (P : HgPar p q e1 e2 s1 s2 t1 t2) {y : Space} (h : hgInS s1 s2 t1 t2 y) :
    -e2 ≤ y 1 ∧ y 1 ≤ 1 + e1 := by
  have u1 := hgRoof_le P.hs1 P.hs2 P.h1 P.h2 (y 0)
  have u2 := hgRoof_le P.ht1 P.ht2 P.h3 P.h4 (y 0)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- the wall is kept by the translations -/
theorem hgInS_tr (i j : ℤ) (y : Space) :
    hgInS s1 s2 t1 t2 (A.symm (hgTr A i j y)) ↔ hgInS s1 s2 t1 t2 (A.symm y) := by
  have h := hgTr_co A i j y
  have h0 : (A.symm (hgTr A i j y)) 0 = i + (A.symm y) 0 := by rw [h]; simp
  have h1 : (A.symm (hgTr A i j y)) 1 = (A.symm y) 1 := by rw [h]; simp
  unfold hgInS
  rw [h0, h1, hgRoof_int_add, hgRoof_int_add]

/-- (i) the translates of the piece fill the wall -/
theorem hg_S_tile (P : HgPar p q e1 e2 s1 s2 t1 t2) (z : Space) (hz : hgInS s1 s2 t1 t2 (A.symm z)) :
    ∃ (i j : ℤ) (y : Space), y ∈ A '' Octahedra.hexGableFam p q e1 e2 ∧ hgTr A i j y = z := by
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = ⌊(A.symm z) 0⌋ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊(A.symm z) 2⌋ := ⟨_, rfl⟩
  have fi1 : (i : ℝ) ≤ (A.symm z) 0 := by rw [hi]; exact Int.floor_le _
  have fi2 : (A.symm z) 0 < i + 1 := by rw [hi]; exact Int.lt_floor_add_one _
  have fj1 : (j : ℝ) ≤ (A.symm z) 2 := by rw [hj]; exact Int.floor_le _
  have fj2 : (A.symm z) 2 < j + 1 := by rw [hj]; exact Int.lt_floor_add_one _
  obtain ⟨y, hy⟩ : ∃ y, hgTr A i j y = z := ⟨(hgTr A i j).symm z, AffineIsometryEquiv.apply_symm_apply _ z⟩
  refine ⟨i, j, y, ?_, hy⟩
  have h := hgTr_co A i j y
  have hS := (hgInS_tr A (s1 := s1) (s2 := s2) (t1 := t1) (t2 := t2) i j y)
  rw [hy] at h hS
  have h0 : (A.symm z) 0 = i + (A.symm y) 0 := by rw [h]; simp
  have h2 : (A.symm z) 2 = j + (A.symm y) 2 := by rw [h]; simp
  rw [hg_memQ A P]
  exact ⟨by linarith, by linarith, by linarith, by linarith, hS.1 hz⟩

/-- (ii) the half-turn about the middle of a side of the upper zigzag exchanges its two sides -/
theorem hgH1_top (P : HgPar p q e1 e2 s1 s2 t1 t2) (x : Space) :
    (A.symm (hgH1 A p e1 x)) 1 ≤ 1 + hgRoof s1 s2 ((A.symm (hgH1 A p e1 x)) 0) ↔
      1 + hgRoof s1 s2 ((A.symm x) 0) ≤ (A.symm x) 1 := by
  rw [hgH1_co0, hgH1_co1, hgRoof_sub P.hp0 P.hp1 P.hs1 P.hs2 P.h1 P.h2]
  constructor <;> intro h <;> linarith

/-- the half-turn about the middle of a side of the lower zigzag exchanges its two sides -/
theorem hgH2_bot (P : HgPar p q e1 e2 s1 s2 t1 t2) (x : Space) :
    -hgRoof t1 t2 ((A.symm (hgH2 A q e2 x)) 0) ≤ (A.symm (hgH2 A q e2 x)) 1 ↔
      (A.symm x) 1 ≤ -hgRoof t1 t2 ((A.symm x) 0) := by
  rw [hgH2_co0, hgH2_co1, hgRoof_sub P.hq0 P.hq1 P.ht1 P.ht2 P.h3 P.h4]
  constructor <;> intro h <;> linarith

/-- **cover**: every point lies in a copy -/
theorem hg_cover (P : HgPar p q e1 e2 s1 s2 t1 t2) (x : Space) :
    ∃ I, x ∈ hgMove A p q e1 e2 I '' (A '' Octahedra.hexGableFam p q e1 e2) := by
  have he1 := P.he1
  have he2 := P.he2
  have hd : 0 < 2 + e1 + e2 := by linarith
  have fin : ∀ (I : ℤ × Bool) (z : Space), hgInS s1 s2 t1 t2 (A.symm z) → hgSlab A p q e1 e2 I z = x →
      ∃ I, x ∈ hgMove A p q e1 e2 I '' (A '' Octahedra.hexGableFam p q e1 e2) := by
    intro I z hz hpz
    obtain ⟨i, j, y, hy, hyz⟩ := hg_S_tile A P z hz
    refine ⟨(I, (i, j)), y, hy, ?_⟩
    rw [hgMove_apply, hyz, hpz]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌈((A.symm x) 1 - (1 + e1)) / (2 + e1 + e2)⌉ := ⟨_, rfl⟩
  have hk1 : ((A.symm x) 1 - (1 + e1)) / (2 + e1 + e2) ≤ k := by rw [hk]; exact Int.le_ceil _
  have hk2 : (k : ℝ) < ((A.symm x) 1 - (1 + e1)) / (2 + e1 + e2) + 1 := by rw [hk]; exact Int.ceil_lt_add_one _
  obtain ⟨x', hx'⟩ : ∃ x', (hgRho A p q e1 e2 ^ k) x' = x :=
    ⟨(hgRho A p q e1 e2 ^ k).symm x, AffineIsometryEquiv.apply_symm_apply _ x⟩
  have hW := hgPow_co1 A p q e1 e2 k x'
  rw [hx'] at hW
  have hw1 : (A.symm x') 1 ≤ 1 + e1 := by
    have := (div_le_iff₀ hd).1 hk1
    linarith
  have hw2 : -1 - e2 < (A.symm x') 1 := by
    have h3 : (k : ℝ) - 1 < ((A.symm x) 1 - (1 + e1)) / (2 + e1 + e2) := by linarith
    have := (lt_div_iff₀ hd).1 h3
    nlinarith
  by_cases hT : (A.symm x') 1 ≤ 1 + hgRoof s1 s2 ((A.symm x') 0)
  · by_cases hB : -hgRoof t1 t2 ((A.symm x') 0) ≤ (A.symm x') 1
    · exact fin (k, false) x' ⟨hB, hT⟩ (by rw [hgSlab_false, hx'])
    · rw [not_le] at hB
      refine fin (k - 1, true) (hgH2 A q e2 x') ⟨(hgH2_bot A P x').2 hB.le, ?_⟩ ?_
      · rw [hgH2_co1]
        linarith [hgRoof_nonneg P.hs1 P.hs2 ((A.symm (hgH2 A q e2 x')) 0)]
      · have hpow : hgRho A p q e1 e2 ^ k = hgRho A p q e1 e2 ^ (k - 1) * hgRho A p q e1 e2 := by
          rw [← zpow_add_one, sub_add_cancel]
        rw [hgSlab_true, ← hx', hpow, AffineIsometryEquiv.coe_mul, Function.comp_apply, hgRho_apply]
  · rw [not_le] at hT
    refine fin (k, true) (hgH1 A p e1 x') ⟨?_, (hgH1_top A P x').2 hT.le⟩ ?_
    · rw [hgH1_co1]
      linarith [hgRoof_nonneg P.ht1 P.ht2 ((A.symm (hgH1 A p e1 x')) 0)]
    · rw [hgSlab_true, hgH1_invol, hx']

theorem hg_dir_co (P : HgPar p q e1 e2 s1 s2 t1 t2) {y : Space}
    (hy : y ∈ interior (A '' Octahedra.hexGableFam p q e1 e2)) (v : Space) :
    ∃ t : ℝ, 0 < t ∧ hgInQ s1 s2 t1 t2 (A.symm y + t • v) := by
  obtain ⟨t, ht, h⟩ := gf_dir hy (A v)
  rw [hg_memQ A P] at h
  refine ⟨t, ht, ?_⟩
  simpa using h

/-- the interior of the piece lies strictly inside its eight face planes -/
theorem hg_intQ (P : HgPar p q e1 e2 s1 s2 t1 t2) {y : Space}
    (hy : y ∈ interior (A '' Octahedra.hexGableFam p q e1 e2)) :
    0 < (A.symm y) 0 ∧ (A.symm y) 0 < 1 ∧ 0 < (A.symm y) 2 ∧ (A.symm y) 2 < 1 ∧
      -hgRoof t1 t2 ((A.symm y) 0) < (A.symm y) 1 ∧ (A.symm y) 1 < 1 + hgRoof s1 s2 ((A.symm y) 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht, h, -⟩ := hg_dir_co A P hy !₂[-1, 0, 0]
    have e : (A.symm y + t • (!₂[-1, 0, 0] : Space)) 0 = (A.symm y) 0 - t := by simp; ring
    rw [e] at h; linarith
  · obtain ⟨t, ht, -, h, -⟩ := hg_dir_co A P hy !₂[1, 0, 0]
    have e : (A.symm y + t • (!₂[1, 0, 0] : Space)) 0 = (A.symm y) 0 + t := by simp
    rw [e] at h; linarith
  · obtain ⟨t, ht, -, -, h, -⟩ := hg_dir_co A P hy !₂[0, 0, -1]
    have e : (A.symm y + t • (!₂[0, 0, -1] : Space)) 2 = (A.symm y) 2 - t := by simp; ring
    rw [e] at h; linarith
  · obtain ⟨t, ht, -, -, -, h, -⟩ := hg_dir_co A P hy !₂[0, 0, 1]
    have e : (A.symm y + t • (!₂[0, 0, 1] : Space)) 2 = (A.symm y) 2 + t := by simp
    rw [e] at h; linarith
  · obtain ⟨t, ht, -, -, -, -, h, -⟩ := hg_dir_co A P hy !₂[0, -1, 0]
    have e0' : (A.symm y + t • (!₂[0, -1, 0] : Space)) 0 = (A.symm y) 0 := by simp
    have e1' : (A.symm y + t • (!₂[0, -1, 0] : Space)) 1 = (A.symm y) 1 - t := by simp; ring
    rw [e0', e1'] at h; linarith
  · obtain ⟨t, ht, -, -, -, -, -, h⟩ := hg_dir_co A P hy !₂[0, 1, 0]
    have e0' : (A.symm y + t • (!₂[0, 1, 0] : Space)) 0 = (A.symm y) 0 := by simp
    have e1' : (A.symm y + t • (!₂[0, 1, 0] : Space)) 1 = (A.symm y) 1 + t := by simp
    rw [e0', e1'] at h; linarith

/-- the open wall in lattice coordinates -/
def hgInSs (s1 s2 t1 t2 : ℝ) (y : Space) : Prop :=
  -hgRoof t1 t2 (y 0) < y 1 ∧ y 1 < 1 + hgRoof s1 s2 (y 0)

theorem hgInSs_range (P : HgPar p q e1 e2 s1 s2 t1 t2) {y : Space} (h : hgInSs s1 s2 t1 t2 y) :
    -e2 < y 1 ∧ y 1 < 1 + e1 := by
  have u1 := hgRoof_le P.hs1 P.hs2 P.h1 P.h2 (y 0)
  have u2 := hgRoof_le P.ht1 P.ht2 P.h3 P.h4 (y 0)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- a wall and an overturned wall have no common interior point -/
theorem hg_slab_ft (P : HgPar p q e1 e2 s1 s2 t1 t2) (k k' : ℤ) (z z' : Space)
    (hz : hgInSs s1 s2 t1 t2 (A.symm z)) (hz' : hgInSs s1 s2 t1 t2 (A.symm z'))
    (h : (hgRho A p q e1 e2 ^ k) z = (hgRho A p q e1 e2 ^ k') (hgH1 A p e1 z')) : False := by
  have he1 := P.he1
  have he2 := P.he2
  have hd : 0 < 2 + e1 + e2 := by linarith
  have r := hgInSs_range P hz
  have r' := hgInSs_range P hz'
  have hW : (A.symm z) 1 + k * (2 + e1 + e2) = (2 + e1 - (A.symm z') 1) + k' * (2 + e1 + e2) := by
    rw [← hgPow_co1, h, hgPow_co1, hgH1_co1]
  rcases gf_int2 hd k k' _ _ hW (by linarith [r.1, r.2, r'.1, r'.2]) (by linarith [r.1, r.2, r'.1, r'.2]) with hk | hk
  · subst hk
    have hzz : z = hgH1 A p e1 z' := (hgRho A p q e1 e2 ^ k).injective h
    have h2 := hz.2
    rw [hzz, hgH1_co1, hgH1_co0, hgRoof_sub P.hp0 P.hp1 P.hs1 P.hs2 P.h1 P.h2] at h2
    linarith [hz'.2]
  · subst hk
    rw [zpow_add_one, AffineIsometryEquiv.coe_mul, Function.comp_apply] at h
    have h3 : hgRho A p q e1 e2 z = hgH1 A p e1 z' := (hgRho A p q e1 e2 ^ k').injective h
    rw [hgRho_apply] at h3
    have hzz : hgH2 A q e2 z = z' := (hgH1 A p e1).injective h3
    have h1 := hz'.1
    rw [← hzz, hgH2_co1, hgH2_co0, hgRoof_sub P.hq0 P.hq1 P.ht1 P.ht2 P.h3 P.h4] at h1
    linarith [hz.1]

/-- two walls with a common interior point are the same wall -/
theorem hg_slab_unique (P : HgPar p q e1 e2 s1 s2 t1 t2) (I J : ℤ × Bool) (z z' : Space)
    (hz : hgInSs s1 s2 t1 t2 (A.symm z)) (hz' : hgInSs s1 s2 t1 t2 (A.symm z'))
    (h : hgSlab A p q e1 e2 I z = hgSlab A p q e1 e2 J z') : I = J := by
  have he1 := P.he1
  have he2 := P.he2
  have hd : 0 < 2 + e1 + e2 := by linarith
  have r := hgInSs_range P hz
  have r' := hgInSs_range P hz'
  obtain ⟨k, ε⟩ := I
  obtain ⟨k', ε'⟩ := J
  cases ε <;> cases ε'
  · rw [hgSlab_false, hgSlab_false] at h
    have hW : (A.symm z) 1 + k * (2 + e1 + e2) = (A.symm z') 1 + k' * (2 + e1 + e2) := by
      rw [← hgPow_co1, h, hgPow_co1]
    rw [gf_int1 hd k k' _ _ hW (by linarith [r.1, r.2, r'.1, r'.2]) (by linarith [r.1, r.2, r'.1, r'.2])]
  · rw [hgSlab_false, hgSlab_true] at h
    exact (hg_slab_ft A P k k' z z' hz hz' h).elim
  · rw [hgSlab_true, hgSlab_false] at h
    exact (hg_slab_ft A P k' k z' z hz' hz h.symm).elim
  · rw [hgSlab_true, hgSlab_true] at h
    have hW : (2 + e1 - (A.symm z) 1) + k * (2 + e1 + e2) = (2 + e1 - (A.symm z') 1) + k' * (2 + e1 + e2) := by
      rw [← hgH1_co1 A p e1, ← hgH1_co1 A p e1, ← hgPow_co1, h, hgPow_co1]
    rw [gf_int1 hd k k' _ _ hW (by linarith [r.1, r.2, r'.1, r'.2]) (by linarith [r.1, r.2, r'.1, r'.2])]

/-- an interior point of a copy, seen in its wall -/
theorem hg_int_copy (P : HgPar p q e1 e2 s1 s2 t1 t2) (I : (ℤ × Bool) × (ℤ × ℤ)) (x : Space)
    (hx : x ∈ interior (hgMove A p q e1 e2 I '' (A '' Octahedra.hexGableFam p q e1 e2))) :
    ∃ z : Space, hgInSs s1 s2 t1 t2 (A.symm z) ∧ ⌊(A.symm z) 0⌋ = I.2.1 ∧ ⌊(A.symm z) 2⌋ = I.2.2 ∧
      hgSlab A p q e1 e2 I.1 z = x := by
  have hI : interior (hgMove A p q e1 e2 I '' (A '' Octahedra.hexGableFam p q e1 e2)) =
      hgMove A p q e1 e2 I '' interior (A '' Octahedra.hexGableFam p q e1 e2) :=
    ((hgMove A p q e1 e2 I).toHomeomorph.image_interior _).symm
  rw [hI] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨a, b, c, d, hB, hT⟩ := hg_intQ A P hy
  have h := hgTr_co A I.2.1 I.2.2 y
  have h0 : (A.symm (hgTr A I.2.1 I.2.2 y)) 0 = I.2.1 + (A.symm y) 0 := by rw [h]; simp
  have h1 : (A.symm (hgTr A I.2.1 I.2.2 y)) 1 = (A.symm y) 1 := by rw [h]; simp
  have h2 : (A.symm (hgTr A I.2.1 I.2.2 y)) 2 = I.2.2 + (A.symm y) 2 := by rw [h]; simp
  refine ⟨hgTr A I.2.1 I.2.2 y, ⟨?_, ?_⟩, ?_, ?_, hyx⟩
  · rw [h0, h1, hgRoof_int_add]; exact hB
  · rw [h0, h1, hgRoof_int_add]; exact hT
  · rw [h0, Int.floor_eq_iff]; constructor <;> linarith
  · rw [h2, Int.floor_eq_iff]; constructor <;> linarith

/-- **disjoint interiors** -/
theorem hg_disjoint (P : HgPar p q e1 e2 s1 s2 t1 t2) :
    Pairwise fun I J => Disjoint (interior (hgMove A p q e1 e2 I '' (A '' Octahedra.hexGableFam p q e1 e2)))
      (interior (hgMove A p q e1 e2 J '' (A '' Octahedra.hexGableFam p q e1 e2))) := by
  intro I J hIJ
  rw [Set.disjoint_left]
  intro x hxI hxJ
  apply hIJ
  obtain ⟨z, hz, hi, hj, hzx⟩ := hg_int_copy A P I x hxI
  obtain ⟨z', hz', hi', hj', hzx'⟩ := hg_int_copy A P J x hxJ
  have hp : I.1 = J.1 := hg_slab_unique A P I.1 J.1 z z' hz hz' (hzx.trans hzx'.symm)
  rw [← hp] at hzx'
  have hzz : z = z' := (hgSlab A p q e1 e2 I.1).injective (hzx.trans hzx'.symm)
  subst hzz
  exact Prod.ext hp (Prod.ext (hi.symm.trans hi') (hj.symm.trans hj'))

/-- **locally finite** -/
theorem hg_locfin (P : HgPar p q e1 e2 s1 s2 t1 t2) (B : Set Space) (hB : Bornology.IsBounded B) :
    {I | (hgMove A p q e1 e2 I '' (A '' Octahedra.hexGableFam p q e1 e2) ∩ B).Nonempty}.Finite := by
  have he1 := P.he1
  have he2 := P.he2
  have hd : 0 < 2 + e1 + e2 := by linarith
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖(A.symm : Space →L[ℝ] Space)‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact norm_nonneg _
  -- the walls that meet `B`
  have hA : ∀ I, (hgMove A p q e1 e2 I '' (A '' Octahedra.hexGableFam p q e1 e2) ∩ B).Nonempty →
      I.1 ∈ (Set.Icc (-⌈(C * R + (2 + e1 + e2)) / (2 + e1 + e2)⌉) ⌈(C * R + (2 + e1 + e2)) / (2 + e1 + e2)⌉ ×ˢ
        (Set.univ : Set Bool)) := by
    rintro ⟨⟨k, ε⟩, i, j⟩ ⟨x, ⟨y, hy, hyx⟩, hxB⟩
    rw [hg_memQ A P] at hy
    obtain ⟨a, b, c, d, hS⟩ := hy
    have hSz : hgInS s1 s2 t1 t2 (A.symm (hgTr A i j y)) := (hgInS_tr A i j y).2 hS
    have r := hgInS_range P hSz
    have hxn := (abs_le.1 ((gf_co_le A x 1).trans (mul_le_mul_of_nonneg_left (hR x hxB) (norm_nonneg _))))
    rw [← hC] at hxn
    rw [hgMove_apply] at hyx
    have hkb : -(C * R + (2 + e1 + e2)) ≤ k * (2 + e1 + e2) ∧ k * (2 + e1 + e2) ≤ C * R + (2 + e1 + e2) := by
      cases ε
      · rw [hgSlab_false] at hyx
        have hW := hgPow_co1 A p q e1 e2 k (hgTr A i j y)
        rw [hyx] at hW
        constructor <;> linarith [r.1, r.2, hxn.1, hxn.2]
      · rw [hgSlab_true] at hyx
        have hW := hgPow_co1 A p q e1 e2 k (hgH1 A p e1 (hgTr A i j y))
        rw [hyx, hgH1_co1] at hW
        constructor <;> linarith [r.1, r.2, hxn.1, hxn.2]
    have u1 : (k : ℝ) ≤ ⌈(C * R + (2 + e1 + e2)) / (2 + e1 + e2)⌉ :=
      ((le_div_iff₀ hd).2 hkb.2).trans (Int.le_ceil _)
    have u2 : (-k : ℝ) ≤ ⌈(C * R + (2 + e1 + e2)) / (2 + e1 + e2)⌉ :=
      ((le_div_iff₀ hd).2 (by linarith [hkb.1])).trans (Int.le_ceil _)
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · have : -(⌈(C * R + (2 + e1 + e2)) / (2 + e1 + e2)⌉ : ℝ) ≤ k := by linarith
      exact_mod_cast this
    · exact_mod_cast u1
  -- the pieces of one wall that meet `B`
  have hBf : ∀ I : ℤ × Bool, {ij : ℤ × ℤ |
      (hgMove A p q e1 e2 (I, ij) '' (A '' Octahedra.hexGableFam p q e1 e2) ∩ B).Nonempty}.Finite := by
    intro I
    obtain ⟨z0, hz0⟩ : ∃ z0, hgSlab A p q e1 e2 I z0 = 0 :=
      ⟨(hgSlab A p q e1 e2 I).symm 0, AffineIsometryEquiv.apply_symm_apply _ 0⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈C * (R + ‖z0‖) + 1⌉ := ⟨_, rfl⟩
    refine ((Set.finite_Icc (-m) m).prod (Set.finite_Icc (-m) m)).subset ?_
    rintro ⟨i, j⟩ ⟨x, ⟨y, hy, hyx⟩, hxB⟩
    rw [hg_memQ A P] at hy
    obtain ⟨a, b, c, d, -⟩ := hy
    rw [hgMove_apply] at hyx
    have hz : ‖hgTr A i j y‖ ≤ R + ‖z0‖ := by
      have h1 : dist (hgTr A i j y) z0 = dist x 0 := by
        rw [← (hgSlab A p q e1 e2 I).dist_map, hyx, hz0]
      rw [dist_eq_norm, dist_zero_right] at h1
      have h2 := norm_add_le (hgTr A i j y - z0) z0
      rw [sub_add_cancel] at h2
      linarith [hR x hxB]
    have h := hgTr_co A i j y
    have h0 : (A.symm (hgTr A i j y)) 0 = i + (A.symm y) 0 := by rw [h]; simp
    have h2 : (A.symm (hgTr A i j y)) 2 = j + (A.symm y) 2 := by rw [h]; simp
    have b0 := abs_le.1 ((gf_co_le A (hgTr A i j y) 0).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
    have b2 := abs_le.1 ((gf_co_le A (hgTr A i j y) 2).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
    rw [← hC, h0] at b0
    rw [← hC, h2] at b2
    have hmc : C * (R + ‖z0‖) + 1 ≤ m := by rw [hm]; exact Int.le_ceil _
    have i1 : -(m : ℝ) ≤ i := by linarith [b0.1]
    have i2 : (i : ℝ) ≤ m := by linarith [b0.2]
    have j1 : -(m : ℝ) ≤ j := by linarith [b2.1]
    have j2 : (j : ℝ) ≤ m := by linarith [b2.2]
    exact ⟨⟨by exact_mod_cast i1, by exact_mod_cast i2⟩, ⟨by exact_mod_cast j1, by exact_mod_cast j2⟩⟩
  have hKS : (Set.Icc (-⌈(C * R + (2 + e1 + e2)) / (2 + e1 + e2)⌉) ⌈(C * R + (2 + e1 + e2)) / (2 + e1 + e2)⌉ ×ˢ
      (Set.univ : Set Bool)).Finite := (Set.finite_Icc _ _).prod Set.finite_univ
  refine (hKS.biUnion fun I _ => (hBf I).image (fun ij => (I, ij))).subset ?_
  intro I hI
  simp only [Set.mem_iUnion]
  exact ⟨I.1, hA I hI, I.2, hI, rfl⟩

/-- the piece is a convex body -/
theorem hg_body (P : HgPar p q e1 e2 s1 s2 t1 t2) : IsConvexBody (A '' Octahedra.hexGableFam p q e1 e2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).image A.continuous
  · exact (convex_convexHull ℝ _).is_linear_image A.isLinear
  · have hc : ∀ i : Fin 3, Continuous fun x : Space => (A.symm x) i := fun i =>
      (EuclideanSpace.proj i).continuous.comp A.symm.continuous
    have hO : IsOpen {x : Space | (0 < (A.symm x) 0 ∧ (A.symm x) 0 < 1) ∧ (0 < (A.symm x) 1 ∧ (A.symm x) 1 < 1) ∧
        (0 < (A.symm x) 2 ∧ (A.symm x) 2 < 1)} :=
      (((isOpen_lt continuous_const (hc 0)).and (isOpen_lt (hc 0) continuous_const)).and
        (((isOpen_lt continuous_const (hc 1)).and (isOpen_lt (hc 1) continuous_const)).and
          ((isOpen_lt continuous_const (hc 2)).and (isOpen_lt (hc 2) continuous_const))))
    have hsub : {x : Space | (0 < (A.symm x) 0 ∧ (A.symm x) 0 < 1) ∧ (0 < (A.symm x) 1 ∧ (A.symm x) 1 < 1) ∧
        (0 < (A.symm x) 2 ∧ (A.symm x) 2 < 1)} ⊆ A '' Octahedra.hexGableFam p q e1 e2 := by
      rintro x ⟨⟨a, b⟩, ⟨c, d⟩, ⟨f, g⟩⟩
      rw [hg_memQ A P]
      have u1 := hgRoof_nonneg P.hs1 P.hs2 ((A.symm x) 0)
      have u2 := hgRoof_nonneg P.ht1 P.ht2 ((A.symm x) 0)
      exact ⟨a.le, b.le, f.le, g.le, by linarith, by linarith⟩
    refine ⟨A !₂[1 / 2, 1 / 2, 1 / 2], interior_maximal hsub hO ?_⟩
    simp only [mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply]
    norm_num

end Motions

/-- **8-I, every member**: every invertible linear image of the prism of height 1 over the gabled square with apices
`(p, 1 + e1)` and `(q, -e2)` fills space, so every right or inclined prism over a hexagon with two opposite sides
parallel and equal does -/
theorem goldberg8Ifam_image (p q e1 e2 : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (he1 : 0 < e1)
    (he2 : 0 < e2) (A : Space ≃L[ℝ] Space) : FillsSpace (A '' Octahedra.hexGableFam p q e1 e2) :=
  have P := hgPar_mk hp0 hp1 hq0 hq1 he1 he2
  ⟨(ℤ × Bool) × (ℤ × ℤ), hgMove A p q e1 e2, hg_body A P, inferInstance,
    eq_univ_of_forall fun x => by
      obtain ⟨I, hI⟩ := hg_cover A P x
      exact mem_iUnion.2 ⟨I, hI⟩,
    hg_disjoint A P, hg_locfin A P⟩

end GoldbergRevisited
