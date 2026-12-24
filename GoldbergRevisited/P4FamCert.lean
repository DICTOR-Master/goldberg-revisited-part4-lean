module

public import GoldbergRevisited.P4CutCert
public import GoldbergRevisited.P4CutFS16q  -- lane import (scripts/chain_tail.py)

@[expose] public section

/-!
# Face data from slacks

`faceData_of_slack`: the face data of the hull of the corners `V`, from the face planes `N`, the incidences `I` and, for each
corner and plane, the slack `S i j = d_j - n_j · V i`, which is zero on the plane and positive off it. Everything else in
`Octahedra.FaceData` then follows from the incidence table alone (distinct corners have distinct rows; each face has three
corners with a second face through the first two and not the third, and a third face through the first and not the second).
This is the form used for the families: the slacks are polynomials in the parameters.
-/

namespace GoldbergRevisited

open Set

theorem inner3v (a b c x y z : ℝ) : inner ℝ (!₂[a, b, c] : Space) (!₂[x, y, z] : Space) = a * x + b * y + c * z := by
  rw [inner3]; simp

theorem faceData_of_slack {P : Set Space} {nv nf ne : ℕ} {fs vs : List (ℕ × ℕ)} (V : Fin nv → Space) (N : Fin nf → Space × ℝ)
    (I : Fin nv → Fin nf → Bool) (S : Fin nv → Fin nf → ℝ) (W : Fin nf → Fin nv × Fin nv × Fin nv × Fin nf × Fin nf)
    (hP : P = convexHull ℝ (Set.range V))
    (hS : ∀ i j, inner ℝ (N j).1 (V i) + S i j = (N j).2 ∧ (if I i j = true then S i j = 0 else 0 < S i j))
    (hrow : ∀ i i', i ≠ i' → ∃ j, I i j ≠ I i' j)
    (hoff : ∀ j, ∃ i, I i j = false)
    (hW : ∀ j, I (W j).1 j = true ∧ I (W j).2.1 j = true ∧ I (W j).2.2.1 j = true ∧ I (W j).1 (W j).2.2.2.1 = true ∧
      I (W j).2.1 (W j).2.2.2.1 = true ∧ I (W j).2.2.1 (W j).2.2.2.1 = false ∧ I (W j).1 (W j).2.2.2.2 = true ∧
      I (W j).2.1 (W j).2.2.2.2 = false)
    (hcomb : (∀ i, 3 ≤ (Finset.univ.filter fun j => I i j = true).card) ∧
      (∀ j k, j ≠ k → ∃ i, I i j ≠ I i k) ∧
      (Finset.univ.filter fun p : Fin nf × Fin nf =>
        p.1 < p.2 ∧ 2 ≤ (Finset.univ.filter fun i => I i p.1 = true ∧ I i p.2 = true).card).card = ne ∧
      nv + nf = ne + 2 ∧
      (∀ q ∈ fs, (Finset.univ.filter fun j => (Finset.univ.filter fun i => I i j = true).card = q.1).card = q.2) ∧
      (∀ q ∈ vs, (Finset.univ.filter fun i => (Finset.univ.filter fun j => I i j = true).card = q.1).card = q.2) ∧
      (fs.map Prod.snd).sum = nf ∧ (vs.map Prod.snd).sum = nv) :
    Octahedra.FaceData P nv nf ne fs vs := by
  have hval : ∀ i j, I i j = true → inner ℝ (N j).1 (V i) = (N j).2 := by
    intro i j h; have h1 := hS i j; rw [if_pos h] at h1; linarith [h1.1, h1.2]
  have hlt : ∀ i j, I i j = false → inner ℝ (N j).1 (V i) < (N j).2 := by
    intro i j h; have h1 := hS i j; rw [if_neg (by rw [h]; decide)] at h1; linarith [h1.1, h1.2]
  have hiff : ∀ i j, inner ℝ (N j).1 (V i) = (N j).2 ↔ I i j = true := by
    intro i j; constructor
    · intro h; by_contra hc
      have := hlt i j (by simpa using hc); linarith
    · exact hval i j
  refine ⟨V, N, I, hP, ?_, ?_, hiff, ?_, ?_, hcomb⟩
  · intro i i' h
    by_contra hne
    obtain ⟨j, hj⟩ := hrow i i' hne
    apply hj
    have h1 := hiff i j; have h2 := hiff i' j; rw [h] at h1
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
  · intro i j
    cases h : I i j with
    | true => exact (hval i j h).le
    | false => exact (hlt i j h).le
  · intro j h0
    obtain ⟨i, hi⟩ := hoff j
    have a := hval (W j).1 j (hW j).1
    have b := hlt i j hi
    rw [h0, inner_zero_left] at a b
    linarith
  · intro j
    obtain ⟨h1, h2, h3, k1, k2, k3, m1, m2⟩ := hW j
    refine ⟨(W j).1, (W j).2.1, (W j).2.2.1, h1, h2, h3, ?_⟩
    rw [LinearIndependent.pair_iff]; intro s t h
    have ek := congrArg (fun z => inner ℝ (N (W j).2.2.2.1).1 z) h
    have em := congrArg (fun z => inner ℝ (N (W j).2.2.2.2).1 z) h
    simp only [inner_add_right, inner_smul_right, inner_sub_right, inner_zero_right] at ek em
    have a1 := hval _ _ k1; have a2 := hval _ _ k2; have a3 := hlt _ _ k3
    have b1 := hval _ _ m1; have b2 := hlt _ _ m2
    rw [a1, a2] at ek; rw [b1] at em
    have ht : t = 0 := by
      have e : t * (inner ℝ (N (W j).2.2.2.1).1 (V (W j).2.2.1) - (N (W j).2.2.2.1).2) = 0 := by linarith
      rcases mul_eq_zero.1 e with h | h
      · exact h
      · linarith
    rw [ht] at em
    have hs : s = 0 := by
      have e : s * (inner ℝ (N (W j).2.2.2.2).1 (V (W j).2.1) - (N (W j).2.2.2.2).2) = 0 := by linarith
      rcases mul_eq_zero.1 e with h | h
      · exact h
      · linarith
    exact ⟨hs, ht⟩

/-- `cross_mem` with a common denominator `D` for the weights and the crossing parameter `tn / td`: for corners and weights
that are polynomials in parameters -/
theorem cross_memD {n m : ℕ} (V : Fin n → Space) (U : Fin m → Space) (nr : Space) (d : ℝ) (i j : Fin n) (k1 k2 k3 : Fin m)
    (n1 n2 n3 D tn td : ℝ) (hD : 0 < D) (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3) (hs : n1 + n2 + n3 = D) (htd : 0 < td)
    (hne : lin3 nr (V j) - lin3 nr (V i) = td) (ht : d - lin3 nr (V i) = tn)
    (hx : D • ((td - tn) • V i + tn • V j) = td • (n1 • U k1 + n2 • U k2 + n3 • U k3)) :
    cutPt (lin3 nr) d (V i) (V j) ∈ convexHull ℝ (Set.range U) := by
  refine cross_mem V U nr d i j k1 k2 k3 (n1 / D) (n2 / D) (n3 / D) (tn / td) (div_nonneg h1 hD.le) (div_nonneg h2 hD.le)
    (div_nonneg h3 hD.le) ?_ ?_ ?_ ?_
  · rw [← add_div, ← add_div, hs]; exact div_self hD.ne'
  · rw [hne]; exact htd.ne'
  · rw [hne, ht]; exact div_mul_cancel₀ tn htd.ne'
  · have h0 : D ≠ 0 := hD.ne'
    have h0' : td ≠ 0 := htd.ne'
    have key : (1 / (D * td)) • (D • ((td - tn) • V i + tn • V j)) = (1 / (D * td)) • (td • (n1 • U k1 + n2 • U k2 + n3 • U k3)) := by
      rw [hx]
    have e1 : (1 - tn / td) • V i + (tn / td) • V j = (1 / (D * td)) • (D • ((td - tn) • V i + tn • V j)) := by
      match_scalars <;> field_simp
    have e2 : (n1 / D) • U k1 + (n2 / D) • U k2 + (n3 / D) • U k3 = (1 / (D * td)) • (td • (n1 • U k1 + n2 • U k2 + n3 • U k3)) := by
      rw [smul_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1
        · congr 1; field_simp
        · congr 1; field_simp
      · congr 1; field_simp
    rw [e1, e2, key]

/-- a point `x` with `D • x` a nonnegative combination, of total weight `D > 0`, of three corners -/
theorem mem_hull_threeD {m : ℕ} (U : Fin m → Space) (k1 k2 k3 : Fin m) (n1 n2 n3 D : ℝ) (hD : 0 < D) (h1 : 0 ≤ n1) (h2 : 0 ≤ n2)
    (h3 : 0 ≤ n3) (hs : n1 + n2 + n3 = D) {x : Space} (hx : D • x = n1 • U k1 + n2 • U k2 + n3 • U k3) :
    x ∈ convexHull ℝ (Set.range U) := by
  refine mem_hull_three U k1 k2 k3 (n1 / D) (n2 / D) (n3 / D) (div_nonneg h1 hD.le) (div_nonneg h2 hD.le) (div_nonneg h3 hD.le) ?_ ?_
  · rw [← add_div, ← add_div, hs]; exact div_self hD.ne'
  · have h0 : D ≠ 0 := hD.ne'
    have e : x = (1 / D) • (D • x) := by rw [smul_smul, one_div, inv_mul_cancel₀ h0, one_smul]
    rw [e, hx, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    · congr 1; field_simp

/-- the crossing point of `[V i, V j]` in the hull of `U`, from two points `A`, `B` of that hull with
`(td - tn) V i + tn V j = (td - tn) A + tn B` (for a cell with a mirror plane: the projections of the two corners) -/
theorem cross_mem2 {n m : ℕ} (V : Fin n → Space) (U : Fin m → Space) (nr : Space) (d : ℝ) (i j : Fin n) {A B : Space}
    (hA : A ∈ convexHull ℝ (Set.range U)) (hB : B ∈ convexHull ℝ (Set.range U)) (tn td : ℝ) (htn : 0 ≤ tn) (hle : 0 ≤ td - tn)
    (htd : 0 < td) (hne : lin3 nr (V j) - lin3 nr (V i) = td) (ht : d - lin3 nr (V i) = tn)
    (hx : (td - tn) • V i + tn • V j = (td - tn) • A + tn • B) : cutPt (lin3 nr) d (V i) (V j) ∈ convexHull ℝ (Set.range U) := by
  have e : cutPt (lin3 nr) d (V i) (V j) = ((td - tn) / td) • A + (tn / td) • B := by
    rw [cutPt]
    have h1 : lin3 nr (V j) - d = td - tn := by linarith
    rw [h1, hne, ht]
    have h2 := congrArg (fun z : Space => (1 / td) • z) hx
    simp only [smul_add, smul_smul] at h2
    rw [show (td - tn) / td = 1 / td * (td - tn) by ring, show tn / td = 1 / td * tn by ring]; exact h2
  rw [e]
  exact (convex_convexHull ℝ _) hA hB (div_nonneg hle htd.le) (div_nonneg htn htd.le) (by rw [← add_div, sub_add_cancel]; exact div_self htd.ne')

theorem vecD_eq (D n1 n2 n3 : ℝ) (x u1 u2 u3 : Space) (h0 : D * x 0 = n1 * u1 0 + n2 * u2 0 + n3 * u3 0)
    (h1 : D * x 1 = n1 * u1 1 + n2 * u2 1 + n3 * u3 1) (h2 : D * x 2 = n1 * u1 2 + n2 * u2 2 + n3 * u3 2) :
    D • x = n1 • u1 + n2 • u2 + n3 • u3 := by
  ext c; fin_cases c
  · first | exact h0 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h0) | simpa using h0
  · first | exact h1 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h1) | simpa using h1
  · first | exact h2 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h2) | simpa using h2

theorem vec2_eq (s t : ℝ) (v w A B : Space) (h0 : s * v 0 + t * w 0 = s * A 0 + t * B 0)
    (h1 : s * v 1 + t * w 1 = s * A 1 + t * B 1) (h2 : s * v 2 + t * w 2 = s * A 2 + t * B 2) :
    s • v + t • w = s • A + t • B := by
  ext c; fin_cases c
  · first | exact h0 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h0) | simpa using h0
  · first | exact h1 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h1) | simpa using h1
  · first | exact h2 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h2) | simpa using h2

theorem vecDD_eq (D td tn n1 n2 n3 : ℝ) (v w u1 u2 u3 : Space)
    (h0 : D * ((td - tn) * v 0 + tn * w 0) = td * (n1 * u1 0 + n2 * u2 0 + n3 * u3 0))
    (h1 : D * ((td - tn) * v 1 + tn * w 1) = td * (n1 * u1 1 + n2 * u2 1 + n3 * u3 1))
    (h2 : D * ((td - tn) * v 2 + tn * w 2) = td * (n1 * u1 2 + n2 * u2 2 + n3 * u3 2)) :
    D • ((td - tn) • v + tn • w) = td • (n1 • u1 + n2 • u2 + n3 • u3) := by
  ext c; fin_cases c
  · first | exact h0 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h0) | simpa using h0
  · first | exact h1 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h1) | simpa using h1
  · first | exact h2 | (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact h2) | simpa using h2

/-- the diagonal map `diag(a, b, c)` as an equivalence -/
noncomputable def dg3 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : Space ≃L[ℝ] Space :=
  diagE ![a, b, c] (by intro i; fin_cases i <;> simpa)

theorem dg3_apply (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (z : Space) :
    dg3 a b c ha hb hc z = !₂[a * z 0, b * z 1, c * z 2] := by
  rw [dg3, diagE_apply]; ext i; fin_cases i <;> simp [diagL_apply]

/-- a linear equivalence that carries `n · w - d` to a positive multiple of `m · z - e` carries the half-space to the half-space -/
theorem image_halfL (D : Space ≃L[ℝ] Space) (n m : Space) (d e c : ℝ) (hc : 0 < c)
    (h : ∀ w, lin3 m (D w) - e = c * (lin3 n w - d)) : D '' {z | lin3 n z ≤ d} = {z | lin3 m z ≤ e} := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 := h w
    have hw' : lin3 n w ≤ d := hw
    show lin3 m (D w) ≤ e
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hw')]
  · intro hz
    refine ⟨D.symm z, ?_, D.apply_symm_apply z⟩
    have h1 := h (D.symm z); rw [D.apply_symm_apply] at h1
    have hz' : lin3 m z ≤ e := hz
    show lin3 n (D.symm z) ≤ d
    by_contra hx; push_neg at hx
    have h2 := mul_pos hc (sub_pos.mpr hx)
    linarith

theorem slS3_ne : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity

theorem mem_hull_twoD {n : ℕ} (V : Fin n → Space) (i j : Fin n) (tn td : ℝ) (h0 : 0 ≤ tn) (h1 : 0 ≤ td - tn) (hd : 0 < td)
    {x : Space} (hx : td • x = (td - tn) • V i + tn • V j) : x ∈ convexHull ℝ (Set.range V) := by
  have e : x = (1 - tn / td) • V i + (tn / td) • V j := by
    have h2 := congrArg (fun z : Space => (1 / td) • z) hx
    simp only [smul_smul, smul_add] at h2
    rw [show 1 / td * td = 1 from by field_simp, one_smul] at h2
    rw [h2]; congr 1 <;> congr 1 <;> field_simp
  exact mem_hull_two V i j (tn / td) (div_nonneg h0 hd.le) ((div_le_one hd).mpr (by linarith)) e

end GoldbergRevisited
