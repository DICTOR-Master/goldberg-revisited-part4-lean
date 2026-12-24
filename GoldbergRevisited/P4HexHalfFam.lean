module

public import GoldbergRevisited.P4Hex2Fam
public import GoldbergRevisited.P4Hex3Fam
public import GoldbergRevisited.P4HexPrisms
public import GoldbergRevisited.P4HexGableHalf  -- lane import (scripts/chain_tail.py)

@[expose] public section

/-!
# 8-II-s, 8-III-s and their -0 forms: the halves of the symmetric prisms of the second and third families, every member

A right prism over a hexagon with a line of symmetry has a 2-fold axis: that line at mid-height. The half-turn about it maps
the prism to itself and exchanges the two sides of every plane through the axis, so when the prism fills space each half does
(`fillsSpace_half_frame`).

* `hexPrism_half`: this for the right prism over any six points, the line given by a point `(x0, y0)` and a unit direction
  `(cx, sx)`, the symmetry stated as: the reflection in the line permutes the corners.
* `goldberg8IIsfam_fillsSpace`: every hexagon of the second family with a line of symmetry, every height, every plane through
  the axis (8-II-s; at the critical slope 8-II-s-0).
* `goldberg8IIIsfam_image`: the hexagons of the third family with a line of symmetry through the corners `A` and `D`
  (`A = (1 - 2s, s)` in the triangular frame), every size and height, every plane through the axis (8-III-s, 8-III-s-0).
-/

namespace GoldbergRevisited

open Set

theorem isCompact_hexPrism' (V : Fin 6 → ℝ × ℝ) (H : ℝ) : IsCompact (Octahedra.hexPrism V H) := by
  unfold Octahedra.hexPrism
  exact (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).isCompact_convexHull (𝕜 := ℝ)

/-- an involution that exchanges the bottom and top corners maps the prism to itself -/
theorem hexPrism_symm (V : Fin 6 → ℝ × ℝ) (H : ℝ) (g : Space ≃ᵃ[ℝ] Space) (hinv : ∀ z, g (g z) = z)
    (h0 : ∀ i, ∃ j, g !₂[(V i).1, (V i).2, 0] = !₂[(V j).1, (V j).2, H])
    (h1 : ∀ i, ∃ j, g !₂[(V i).1, (V i).2, H] = !₂[(V j).1, (V j).2, 0]) :
    g '' Octahedra.hexPrism V H = Octahedra.hexPrism V H := by
  have hmem : ∀ j : Fin 6, V j ∈ ({V 0, V 1, V 2, V 3, V 4, V 5} : Set (ℝ × ℝ)) := by
    intro j; fin_cases j <;> simp
  have hidx : ∀ P ∈ ({V 0, V 1, V 2, V 3, V 4, V 5} : Set (ℝ × ℝ)), ∃ i, P = V i := by
    intro P hP
    simp only [mem_insert_iff, mem_singleton_iff] at hP
    rcases hP with h | h | h | h | h | h <;> exact ⟨_, h⟩
  have hsub : g '' Octahedra.hexPrism V H ⊆ Octahedra.hexPrism V H := by
    rw [Octahedra.hexPrism, image_hullA]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨v, hv, rfl⟩
    apply subset_convexHull
    rcases hv with ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩
    · obtain ⟨i, rfl⟩ := hidx P hP
      obtain ⟨j, hj⟩ := h0 i
      exact Or.inr ⟨V j, hmem j, hj.symm⟩
    · obtain ⟨i, rfl⟩ := hidx P hP
      obtain ⟨j, hj⟩ := h1 i
      exact Or.inl ⟨V j, hmem j, hj.symm⟩
  exact Set.Subset.antisymm hsub (fun z hz => ⟨g z, hsub ⟨z, hz, rfl⟩, hinv z⟩)

/-! ## the half-turn about a line of the plane `z = H/2` -/

noncomputable def lrM (cx sx : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![cx ^ 2 - sx ^ 2, 2 * cx * sx, 0], ![2 * cx * sx, -(cx ^ 2 - sx ^ 2), 0], ![0, 0, (-1)]]

theorem lrM_ortho {cx sx : ℝ} (hu : cx ^ 2 + sx ^ 2 = 1) : OrthoR (lrM cx sx) := by
  simp only [OrthoR, lrM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | ring1 | linear_combination (cx ^ 2 + sx ^ 2 + 1) * hu

/-- the half-turn about the line through `(x0, y0, H/2)` with direction `(cx, sx, 0)` -/
noncomputable def lrS {cx sx : ℝ} (hu : cx ^ 2 + sx ^ 2 = 1) (x0 y0 H : ℝ) : Space ≃ᵃⁱ[ℝ] Space :=
  isoR (lrM cx sx) (lrM_ortho hu)
    !₂[x0 - ((cx ^ 2 - sx ^ 2) * x0 + 2 * cx * sx * y0), y0 - (2 * cx * sx * x0 - (cx ^ 2 - sx ^ 2) * y0), H]

theorem lrS_apply {cx sx : ℝ} (hu : cx ^ 2 + sx ^ 2 = 1) (x0 y0 H : ℝ) (z : Space) : lrS hu x0 y0 H z =
    !₂[x0 + (cx ^ 2 - sx ^ 2) * (z 0 - x0) + 2 * cx * sx * (z 1 - y0),
      y0 + 2 * cx * sx * (z 0 - x0) - (cx ^ 2 - sx ^ 2) * (z 1 - y0), H - z 2] := by
  ext i; fin_cases i <;> simp [lrS, lrM, isoR_coord] <;> ring

theorem lrS_inv {cx sx : ℝ} (hu : cx ^ 2 + sx ^ 2 = 1) (x0 y0 H : ℝ) (z : Space) : lrS hu x0 y0 H (lrS hu x0 y0 H z) = z := by
  simp only [lrS_apply]
  ext i; fin_cases i
  · show x0 + (cx ^ 2 - sx ^ 2) * (x0 + (cx ^ 2 - sx ^ 2) * (z 0 - x0) + 2 * cx * sx * (z 1 - y0) - x0) + 2 * cx * sx * (y0 + 2 * cx * sx * (z 0 - x0) - (cx ^ 2 - sx ^ 2) * (z 1 - y0) - y0) = z 0
    linear_combination ((cx ^ 2 + sx ^ 2 + 1) * (z 0 - x0)) * hu
  · show y0 + 2 * cx * sx * (x0 + (cx ^ 2 - sx ^ 2) * (z 0 - x0) + 2 * cx * sx * (z 1 - y0) - x0) - (cx ^ 2 - sx ^ 2) * (y0 + 2 * cx * sx * (z 0 - x0) - (cx ^ 2 - sx ^ 2) * (z 1 - y0) - y0) = z 1
    linear_combination ((cx ^ 2 + sx ^ 2 + 1) * (z 1 - y0)) * hu
  · show H - (H - z 2) = z 2
    ring

/-- **halves of a symmetric right prism**: if the right prism over six points fills space and the reflection in a line of the plane permutes the points, then the half of the prism by every plane through that line at mid-height fills space -/
theorem hexPrism_half (V : Fin 6 → ℝ × ℝ) (H : ℝ) (hQ : FillsSpace (Octahedra.hexPrism V H)) {cx sx : ℝ} (x0 y0 : ℝ)
    (hu : cx ^ 2 + sx ^ 2 = 1) (hsym : ∀ i, ∃ j, Octahedra.lineRefl cx sx x0 y0 (V i) = V j) (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) :
    FillsSpace (Octahedra.hexPrism V H ∩ {z | inner ℝ (!₂[-sx * t, cx * t, r] : Space) z ≤ (cx * y0 - sx * x0) * t + r * H / 2}) := by
  have hid : ∀ S : Set Space, ⇑(LinearEquiv.refl ℝ Space) '' S = S := fun S => by ext; simp
  have hP : (lrS hu x0 y0 H).toAffineEquiv '' Octahedra.hexPrism V H = Octahedra.hexPrism V H := by
    refine hexPrism_symm V H _ (lrS_inv hu x0 y0 H) ?_ ?_
    · intro i
      obtain ⟨j, hj⟩ := hsym i
      refine ⟨j, ?_⟩
      show lrS hu x0 y0 H _ = _
      rw [lrS_apply, ← hj]
      ext k; fin_cases k <;> simp [Octahedra.lineRefl]
    · intro i
      obtain ⟨j, hj⟩ := hsym i
      refine ⟨j, ?_⟩
      show lrS hu x0 y0 H _ = _
      rw [lrS_apply, ← hj]
      ext k; fin_cases k <;> simp [Octahedra.lineRefl]
  have h := fillsSpace_half_frame (LinearEquiv.refl ℝ Space) (by rw [hid]; exact hQ) (isCompact_hexPrism' V H) (convex_convexHull ℝ _)
    (lrS hu x0 y0 H).toAffineEquiv (lrS hu x0 y0 H) (fun z => rfl) hP (lrS_inv hu x0 y0 H)
    (n := (!₂[-sx * t, cx * t, r] : Space)) ?_ ((cx * y0 - sx * x0) * t + r * H / 2) ?_
  · rw [hid] at h; exact h
  · intro h0
    apply hn
    have e0 : -sx * t = 0 := by simpa using congrArg (fun w : Space => w 0) h0
    have e1 : cx * t = 0 := by simpa using congrArg (fun w : Space => w 1) h0
    have e2 : r = 0 := by simpa using congrArg (fun w : Space => w 2) h0
    exact ⟨by linear_combination (-sx) * e0 + cx * e1 - t * hu, e2⟩
  · intro z
    show inner ℝ (!₂[-sx * t, cx * t, r] : Space) (lrS hu x0 y0 H z) - _ = _
    rw [lrS_apply, inner3, inner3]
    show -sx * t * (x0 + (cx ^ 2 - sx ^ 2) * (z 0 - x0) + 2 * cx * sx * (z 1 - y0)) + cx * t * (y0 + 2 * cx * sx * (z 0 - x0) - (cx ^ 2 - sx ^ 2) * (z 1 - y0)) + r * (H - z 2) - ((cx * y0 - sx * x0) * t + r * H / 2) = -(-sx * t * z 0 + cx * t * z 1 + r * z 2 - ((cx * y0 - sx * x0) * t + r * H / 2))
    linear_combination (t * sx * (z 0 - x0) - t * cx * (z 1 - y0)) * hu

/-- **8-II-s and 8-II-s-0, every member**: the half of the right prism of every height over every strictly convex hexagon of the second family with a line of symmetry, by every plane through the 2-fold axis -/
theorem goldberg8IIsfam_fillsSpace (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H) (hc : Octahedra.ConvexPos6 (Octahedra.hex2Pts a1 a2 b1 b2 p q))
    {cx sx : ℝ} (x0 y0 : ℝ) (hu : cx ^ 2 + sx ^ 2 = 1)
    (hsym : ∀ i, ∃ j, Octahedra.lineRefl cx sx x0 y0 (Octahedra.hex2Pts a1 a2 b1 b2 p q i) = Octahedra.hex2Pts a1 a2 b1 b2 p q j)
    (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0)) :
    FillsSpace (Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H ∩ {z | inner ℝ (!₂[-sx * t, cx * t, r] : Space) z ≤ (cx * y0 - sx * x0) * t + r * H / 2}) :=
  hexPrism_half _ H (goldberg8IIfam_fillsSpace a1 a2 b1 b2 p q H hH hc) x0 y0 hu hsym t r hn

/-- **the hypotheses are met**: a member (the line of symmetry is the first axis) -/
example : FillsSpace (Octahedra.hexPrism (Octahedra.hex2Pts (-1) 1 (-1) (-1) 5 4) 1 ∩ {z | inner ℝ (!₂[-0 * 1, 1 * 1, 1] : Space) z ≤ (1 * 0 - 0 * 0) * 1 + 1 * 1 / 2}) :=
  goldberg8IIsfam_fillsSpace _ _ _ _ _ _ 1 one_pos (by
    intro i j h1 h2
    fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (simp [Octahedra.hex2Pts] <;> norm_num)) 0 0 (by norm_num)
    (by
      intro i
      refine ⟨![1, 0, 5, 4, 3, 2] i, ?_⟩
      fin_cases i <;> simp [Octahedra.lineRefl, Octahedra.hex2Pts] <;> norm_num) 1 1 (by norm_num)

/-! ## 8-III-s -/

noncomputable def h3sM : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![(-1), (-1), 0], ![0, 0, (-1)]]

theorem h3sM_h (z : Space) : matL h3sM (matL h3sM z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, h3sM]

/-- the half-turn about the 2-fold axis, in the triangular frame -/
noncomputable def h3s' : Space ≃ᵃ[ℝ] Space := affR h3sM h3sM h3sM_h h3sM_h !₂[0, 1, 1]

theorem h3s'_apply (z : Space) : h3s' z = !₂[z 0, 1 - z 0 - z 1, 1 - z 2] := by
  ext i; fin_cases i <;> simp [h3s', affR_coord, h3sM] <;> ring

theorem h3s'_inv (z : Space) : h3s' (h3s' z) = z := by
  ext i; fin_cases i <;> simp [h3s'_apply]

/-- the half-turn about the 2-fold axis, in space -/
noncomputable def h3s (a c : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR p8IIIHR p8IIIHR_ortho !₂[a / 2, a * (√3 / 2), c]

theorem h3s_conj {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (z : Space) : h3s a c (dE ha hc (hexF z)) = dE ha hc (hexF (h3s' z)) := by
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;> simp [h3s, p8IIIHR, isoR_coord, dE_apply, hexF_apply, h3s'_apply] <;> ring_nf <;> (try simp only [h3']) <;> (try ring)

theorem h3s'_P (s : ℝ) : h3s' '' Octahedra.hexPrism (Octahedra.hex3Pts (1 - 2 * s) s) 1 = Octahedra.hexPrism (Octahedra.hex3Pts (1 - 2 * s) s) 1 := by
  refine hexPrism_symm _ 1 _ h3s'_inv ?_ ?_
  · intro i
    refine ⟨![0, 5, 4, 3, 2, 1] i, ?_⟩
    fin_cases i <;> (rw [h3s'_apply]; ext k; fin_cases k <;> simp [Octahedra.hex3Pts] <;> ring)
  · intro i
    refine ⟨![0, 5, 4, 3, 2, 1] i, ?_⟩
    fin_cases i <;> (rw [h3s'_apply]; ext k; fin_cases k <;> simp [Octahedra.hex3Pts] <;> ring)

/-- **8-III-s and 8-III-s-0, every member**: the half, by every plane through the 2-fold axis, of every image under `diag(a, a, c)` of the right prism over every strictly convex hexagon of the third family with a line of symmetry through the corners `A` and `D` -/
theorem goldberg8IIIsfam_image (s : ℝ) (hc : Octahedra.ConvexPos6 (Octahedra.hex3Pts (1 - 2 * s) s)) (t r : ℝ) (hn : ¬ (t = 0 ∧ r = 0))
    {a c : ℝ} (ha : a ≠ 0) (hc' : c ≠ 0) :
    FillsSpace (dE ha hc' '' (hexF '' (Octahedra.hexPrism (Octahedra.hex3Pts (1 - 2 * s) s) 1 ∩ {z | inner ℝ (!₂[t, 2 * t, r] : Space) z ≤ t + r / 2}))) := by
  have hQ : FillsSpace ((hexF.trans (dE ha hc').toLinearEquiv) '' Octahedra.hexPrism (Octahedra.hex3Pts (1 - 2 * s) s) 1) := by
    have h := goldberg8IIIfam_image (1 - 2 * s) s hc ha hc'
    rw [← Set.image_comp] at h
    exact h
  have h := fillsSpace_half_frame (hexF.trans (dE ha hc').toLinearEquiv) hQ (isCompact_hexPrism' _ 1) (convex_convexHull ℝ _)
    h3s' (h3s a c) (fun z => h3s_conj ha hc' z) (h3s'_P s) h3s'_inv (n := (!₂[t, 2 * t, r] : Space)) ?_ (t + r / 2) ?_
  · rw [show (⇑(hexF.trans (dE ha hc').toLinearEquiv) : Space → Space) = ⇑(dE ha hc') ∘ ⇑hexF from rfl, Set.image_comp] at h
    exact h
  · intro h0
    apply hn
    have e0 : t = 0 := by simpa using congrArg (fun w : Space => w 0) h0
    have e2 : r = 0 := by simpa using congrArg (fun w : Space => w 2) h0
    exact ⟨e0, e2⟩
  · intro z
    rw [h3s'_apply, inner3, inner3]
    show t * z 0 + 2 * t * (1 - z 0 - z 1) + r * (1 - z 2) - (t + r / 2) = -(t * z 0 + 2 * t * z 1 + r * z 2 - (t + r / 2))
    ring

/-- **the hypotheses are met**: a member -/
example : FillsSpace (dE (one_ne_zero (α := ℝ)) (one_ne_zero (α := ℝ)) '' (hexF '' (Octahedra.hexPrism (Octahedra.hex3Pts (1 - 2 * (2/3)) (2/3)) 1 ∩ {z | inner ℝ (!₂[1, 2 * 1, 1] : Space) z ≤ 1 + 1 / 2}))) :=
  goldberg8IIIsfam_image _ (by
    intro i j h1 h2
    fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (simp [Octahedra.hex3Pts] <;> norm_num)) 1 1 (by norm_num) _ _

end GoldbergRevisited
