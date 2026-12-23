module

public import GoldbergRevisited.TruncPrism
public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.FamilyIV  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Truncated prisms over any polygon; parallelepipeds fill space

The truncated prisms of Part I (`tp`) have a triangle as base. Several hexahedra are truncated prisms over a
quadrilateral; here the base is the convex hull of any set `B` of points, and the two ends are planes.

* `hgt c w b = c + ⟪w, b⟫`: an affine height function; `lift d c w b = b + hgt c w b • d`: the point at that height
  above `b` along the lateral direction `d`.
* `pr B d c w c' w'`: the points `b + t • d` with `b ∈ hull B` and `hgt c w b ≤ t ≤ hgt c' w' b`.
* `pr_eq_hull` (**both descriptions**): if `hgt c w ≤ hgt c' w'` on `B`, then `pr B d c w c' w'` is the convex hull of
  the lifted points `lift d c w b`, `lift d c' w' b` (`b ∈ B`). The lift is an affine map, so the lifted hull is the
  hull of the lifted points; a point between the two lifts lies on the segment joining them.
* `pr_slice`: cutting along a middle height.
* `pr_disjoint`: for `B` in a plane `⟪ν, b⟫ = 0` with `⟪ν, d⟫ ≠ 0`, the part below a middle height and the part
  above it have disjoint interiors (they lie on the two sides of the plane `⟪N, z⟫ = c₁`,
  `N = ((1 + ⟪w₁, d⟫) / ⟪ν, d⟫) ν - w₁`, `⟪N, d⟫ = 1`).
* `parallelepiped_fillsSpace`: the parallelepiped with corner `o` and edges `a, b, e` (`det(a, b, e) ≠ 0`) fills
  space: the image of the unit cube (certificate `cubeCert`: one copy, the lattice `ℤ³`) under the linear map with
  columns `a, b, e`, which commutes with the identity, translated by `o`.
-/

namespace GoldbergRevisited

open Set

/-- the affine height `c + ⟪w, b⟫` -/
noncomputable def hgt (c : ℝ) (w b : Space) : ℝ := c + inner ℝ w b

/-- the point at height `hgt c w b` above `b` along `d` -/
noncomputable def lift (d : Space) (c : ℝ) (w b : Space) : Space := b + hgt c w b • d

/-- **the truncated prism** over `hull B` along `d` between the heights `hgt c w` and `hgt c' w'` -/
def pr (B : Set Space) (d : Space) (c : ℝ) (w : Space) (c' : ℝ) (w' : Space) : Set Space :=
  {z | ∃ b ∈ convexHull ℝ B, ∃ t, hgt c w b ≤ t ∧ t ≤ hgt c' w' b ∧ z = b + t • d}

theorem hgt_combo (c : ℝ) (w b₁ b₂ : Space) {a₁ a₂ : ℝ} (h : a₁ + a₂ = 1) :
    hgt c w (a₁ • b₁ + a₂ • b₂) = a₁ * hgt c w b₁ + a₂ * hgt c w b₂ := by
  simp only [hgt, inner_add_right, inner_smul_right]
  linear_combination (-c) * h

/-- the lift as an affine map -/
noncomputable def liftA (d : Space) (c : ℝ) (w : Space) : Space →ᵃ[ℝ] Space where
  toFun := lift d c w
  linear := LinearMap.id + (innerₛₗ ℝ w).smulRight d
  map_vadd' p v := by
    show lift d c w (v + p) = (v + (inner ℝ w v) • d) + lift d c w p
    simp only [lift, hgt, inner_add_right, add_smul]
    abel

theorem liftA_apply (d : Space) (c : ℝ) (w b : Space) : liftA d c w b = lift d c w b := rfl

/-- an inequality of heights on `B` holds on `hull B` -/
theorem hgt_le_hull {B : Set Space} {c c' : ℝ} {w w' : Space} (h : ∀ b ∈ B, hgt c w b ≤ hgt c' w' b) :
    ∀ b ∈ convexHull ℝ B, hgt c w b ≤ hgt c' w' b := by
  have hc : Convex ℝ {b | hgt c w b ≤ hgt c' w' b} := by
    intro x hx y hy a₁ a₂ h₁ h₂ h12
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [hgt_combo c w x y h12, hgt_combo c' w' x y h12]
    nlinarith [mul_le_mul_of_nonneg_left hx h₁, mul_le_mul_of_nonneg_left hy h₂]
  exact fun b hb => convexHull_min h hc hb

/-- a linear equation on `B` holds on `hull B` -/
theorem inner_eq_hull {B : Set Space} {ν : Space} (h : ∀ b ∈ B, inner ℝ ν b = 0) :
    ∀ b ∈ convexHull ℝ B, inner ℝ ν b = 0 := by
  have hc : Convex ℝ {b : Space | inner ℝ ν b = 0} := by
    intro x hx y hy a₁ a₂ _ _ _
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy]
    ring
  exact fun b hb => convexHull_min h hc hb

theorem convex_pr (B : Set Space) (d : Space) (c : ℝ) (w : Space) (c' : ℝ) (w' : Space) :
    Convex ℝ (pr B d c w c' w') := by
  rintro _ ⟨b₁, hb₁, t₁, h₁, h₁', rfl⟩ _ ⟨b₂, hb₂, t₂, h₂, h₂', rfl⟩ a₁ a₂ ha₁ ha₂ h12
  refine ⟨a₁ • b₁ + a₂ • b₂, convex_convexHull ℝ B hb₁ hb₂ ha₁ ha₂ h12, a₁ * t₁ + a₂ * t₂, ?_, ?_, ?_⟩
  · rw [hgt_combo c w b₁ b₂ h12]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha₁, mul_le_mul_of_nonneg_left h₂ ha₂]
  · rw [hgt_combo c' w' b₁ b₂ h12]
    nlinarith [mul_le_mul_of_nonneg_left h₁' ha₁, mul_le_mul_of_nonneg_left h₂' ha₂]
  · simp only [smul_add, add_smul, mul_smul]
    abel

/-- **both descriptions of a truncated prism** -/
theorem pr_eq_hull {B : Set Space} {d : Space} {c c' : ℝ} {w w' : Space}
    (hB : ∀ b ∈ B, hgt c w b ≤ hgt c' w' b) :
    convexHull ℝ (lift d c w '' B ∪ lift d c' w' '' B) = pr B d c w c' w' := by
  apply le_antisymm
  · apply convexHull_min _ (convex_pr B d c w c' w')
    rintro _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨b, subset_convexHull ℝ B hb, _, le_rfl, hB b hb, rfl⟩
    · exact ⟨b, subset_convexHull ℝ B hb, _, hB b hb, le_rfl, rfl⟩
  · rintro _ ⟨b, hb, t, h₁, h₂, rfl⟩
    have hlo : lift d c w b ∈ convexHull ℝ (lift d c w '' B ∪ lift d c' w' '' B) := by
      have : lift d c w b ∈ liftA d c w '' convexHull ℝ B := ⟨b, hb, rfl⟩
      rw [AffineMap.image_convexHull] at this
      exact convexHull_mono subset_union_left this
    have hhi : lift d c' w' b ∈ convexHull ℝ (lift d c w '' B ∪ lift d c' w' '' B) := by
      have : lift d c' w' b ∈ liftA d c' w' '' convexHull ℝ B := ⟨b, hb, rfl⟩
      rw [AffineMap.image_convexHull] at this
      exact convexHull_mono subset_union_right this
    rcases eq_or_lt_of_le (h₁.trans h₂) with heq | hlt
    · have ht : t = hgt c w b := le_antisymm (heq ▸ h₂) h₁
      rw [ht]
      exact hlo
    · set θ := (t - hgt c w b) / (hgt c' w' b - hgt c w b)
      have hpos : 0 < hgt c' w' b - hgt c w b := sub_pos.mpr hlt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h₁) hpos.le
      have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hz : b + t • d = lift d c w b + θ • (lift d c' w' b - lift d c w b) := by
        have e : θ * (hgt c' w' b - hgt c w b) = t - hgt c w b := div_mul_cancel₀ _ hpos.ne'
        simp only [lift]
        rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, e]
        module
      rw [hz]
      exact (convex_convexHull ℝ _).add_smul_sub_mem hlo hhi ⟨hθ0, hθ1⟩

/-- **slicing** a truncated prism along a middle height -/
theorem pr_slice {B : Set Space} {d : Space} {c c₁ c' : ℝ} {w w₁ w' : Space}
    (h₁ : ∀ b ∈ convexHull ℝ B, hgt c w b ≤ hgt c₁ w₁ b) (h₂ : ∀ b ∈ convexHull ℝ B, hgt c₁ w₁ b ≤ hgt c' w' b) :
    pr B d c w c₁ w₁ ∪ pr B d c₁ w₁ c' w' = pr B d c w c' w' := by
  ext z
  constructor
  · rintro (⟨b, hb, t, ht₁, ht₂, rfl⟩ | ⟨b, hb, t, ht₁, ht₂, rfl⟩)
    · exact ⟨b, hb, t, ht₁, ht₂.trans (h₂ b hb), rfl⟩
    · exact ⟨b, hb, t, (h₁ b hb).trans ht₁, ht₂, rfl⟩
  · rintro ⟨b, hb, t, ht₁, ht₂, rfl⟩
    rcases le_total t (hgt c₁ w₁ b) with h | h
    · exact Or.inl ⟨b, hb, t, ht₁, h, rfl⟩
    · exact Or.inr ⟨b, hb, t, h, ht₂, rfl⟩

/-- **the parts below and above a middle height have disjoint interiors** (base in the plane `⟪ν, b⟫ = 0`,
`⟪ν, d⟫ ≠ 0`; the upper part may start at any height above the middle one) -/
theorem pr_disjoint {B : Set Space} {d ν : Space} (hBν : ∀ b ∈ B, inner ℝ ν b = 0) (hνd : inner ℝ ν d ≠ 0)
    {c c₁ c₂ c' : ℝ} {w w₁ w₂ w' : Space} (h₁₂ : ∀ b ∈ convexHull ℝ B, hgt c₁ w₁ b ≤ hgt c₂ w₂ b) :
    Disjoint (interior (pr B d c w c₁ w₁)) (interior (pr B d c₂ w₂ c' w')) := by
  set N : Space := ((1 + inner ℝ w₁ d) / inner ℝ ν d) • ν - w₁
  have hN : ∀ b ∈ convexHull ℝ B, ∀ t : ℝ, inner ℝ N (b + t • d) = t - inner ℝ w₁ b := by
    intro b hb t
    have h0 := inner_eq_hull hBν b hb
    simp only [N, inner_sub_left, real_inner_smul_left, inner_add_right, inner_smul_right, h0]
    field_simp
    ring
  have hNd : inner ℝ N d = 1 := by
    simp only [N, inner_sub_left, real_inner_smul_left]
    field_simp
    ring
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hNd
    exact zero_ne_one hNd
  apply disjoint_interior_of_sides hN0 (c := c₁)
  · rintro _ ⟨b, hb, t, _, ht, rfl⟩
    rw [hN b hb t]
    simp only [hgt] at ht
    linarith
  · rintro _ ⟨b, hb, t, ht, _, rfl⟩
    rw [hN b hb t]
    have := h₁₂ b hb
    simp only [hgt] at ht this
    linarith

/-! ## Parallelepipeds fill space -/

/-- the corners of the unit cube -/
def cubeCorners : List Q3 :=
  [![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 1], ![1, 1, 1], ![0, 1, 1]]

/-- **the certificate for the unit cube**: one copy, the lattice `ℤ³`, six tetrahedra of volume `1/6` (the
orthoschemes `x_σ1 ≥ x_σ2 ≥ x_σ3`, separated by the planes `x = y`, `y = z`, `x = z`) -/
def cubeCert : Cert where
  corners := cubeCorners
  m := 1
  mot := ![⟨![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![0, 0, 0]⟩]
  basis := idBasis
  reach := 1
  normals := [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, -1, 0], ![0, 1, -1], ![1, 0, -1]]
  tets := [(0, 1, 2, 6), (0, 1, 5, 6), (0, 3, 2, 6), (0, 3, 7, 6), (0, 4, 5, 6), (0, 4, 7, 6)]

theorem cubeCert_check : cubeCert.check = true := by decide +kernel

theorem cubeCert_scal : ∀ k, (cubeCert.mot k).scalOK = true := by decide +kernel

/-- **a parallelepiped fills space** -/
theorem parallelepiped_fillsSpace (o a b e : Space) (h : rdet a b e ≠ 0) :
    FillsSpace (convexHull ℝ {o, o + a, o + a + b, o + b, o + e, o + a + e, o + a + b + e, o + b + e}) := by
  have hdet : LinearMap.det (colMap a b e) ≠ 0 := by rw [det_colMap]; exact h
  set L : Space ≃L[ℝ] Space := (LinearMap.equivOfDetNeZero _ hdet).toContinuousLinearEquiv
  have hL : ∀ z, L z = colMap a b e z := fun z => rfl
  have hcomm : ∀ k z, (cubeCert.mot k).linR (L z) = L ((cubeCert.mot k).linR z) := by
    intro k z
    rw [Mot.linR_scal _ (cubeCert_scal k), Mot.linR_scal _ (cubeCert_scal k), map_smul]
  have h1 : FillsSpace (L '' cubeCert.piece) := ⟨_, _, Cert.tiles_conj cubeCert_check L hcomm⟩
  have h2 := fillsSpace_image (AffineIsometryEquiv.constVAdd ℝ Space o) h1
  convert h2 using 1
  rw [Cert.piece, hullL, ← ContinuousLinearEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearMap.image_convexHull, image_hull]
  congr 1
  simp only [cubeCert, cubeCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, image_insert_eq,
    image_singleton, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, hL, colMap_apply,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
  simp [toSp, add_assoc]

/-! ## Quadrilateral bases; two stacked pieces -/

/-- a truncated prism over four base points is the hull of its eight lifted corners -/
theorem pr4_eq_hull {b₀ b₁ b₂ b₃ d : Space} {c c' : ℝ} {w w' : Space}
    (h₀ : hgt c w b₀ ≤ hgt c' w' b₀) (h₁ : hgt c w b₁ ≤ hgt c' w' b₁) (h₂ : hgt c w b₂ ≤ hgt c' w' b₂)
    (h₃ : hgt c w b₃ ≤ hgt c' w' b₃) :
    pr {b₀, b₁, b₂, b₃} d c w c' w' = convexHull ℝ {lift d c w b₀, lift d c w b₁, lift d c w b₂, lift d c w b₃,
      lift d c' w' b₀, lift d c' w' b₁, lift d c' w' b₂, lift d c' w' b₃} := by
  rw [← pr_eq_hull]
  · simp only [image_insert_eq, image_singleton, insert_union, singleton_union]
  · intro b hb
    simp only [mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> assumption

/-- the same, the upper corners listed first -/
theorem pr4_eq_hull' {b₀ b₁ b₂ b₃ d : Space} {c c' : ℝ} {w w' : Space}
    (h₀ : hgt c w b₀ ≤ hgt c' w' b₀) (h₁ : hgt c w b₁ ≤ hgt c' w' b₁) (h₂ : hgt c w b₂ ≤ hgt c' w' b₂)
    (h₃ : hgt c w b₃ ≤ hgt c' w' b₃) :
    pr {b₀, b₁, b₂, b₃} d c w c' w' = convexHull ℝ {lift d c' w' b₀, lift d c' w' b₁, lift d c' w' b₂,
      lift d c' w' b₃, lift d c w b₀, lift d c w b₁, lift d c w b₂, lift d c w b₃} := by
  rw [← pr_eq_hull, union_comm]
  · simp only [image_insert_eq, image_singleton, insert_union, singleton_union]
  · intro b hb
    simp only [mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> assumption

theorem isCompact_pr {B : Set Space} (hB : B.Finite) {d : Space} {c c' : ℝ} {w w' : Space}
    (h : ∀ b ∈ B, hgt c w b ≤ hgt c' w' b) : IsCompact (pr B d c w c' w') := by
  rw [← pr_eq_hull h]
  exact ((hB.image _).union (hB.image _)).isCompact_convexHull (𝕜 := ℝ)

/-- **two stacked pieces**: if the truncated prism between the heights `h₀` and `h₂` fills space and an isometry
carries the part between `h₀` and `h₁` onto the part between `h₁` and `h₂`, the lower part fills space -/
theorem pr_stack2_fillsSpace {B : Set Space} (hBf : B.Finite) {d ν : Space} (hBν : ∀ b ∈ B, inner ℝ ν b = 0)
    (hνd : inner ℝ ν d ≠ 0) {c₀ c₁ c₂ : ℝ} {w₀ w₁ w₂ : Space} (h₀₁ : ∀ b ∈ B, hgt c₀ w₀ b ≤ hgt c₁ w₁ b)
    (h₁₂ : ∀ b ∈ B, hgt c₁ w₁ b ≤ hgt c₂ w₂ b) (hQ : FillsSpace (pr B d c₀ w₀ c₂ w₂)) (σ : Space ≃ᵃⁱ[ℝ] Space)
    (hσ : σ '' pr B d c₀ w₀ c₁ w₁ = pr B d c₁ w₁ c₂ w₂) : FillsSpace (pr B d c₀ w₀ c₁ w₁) := by
  have hs := pr_slice (d := d) (hgt_le_hull h₀₁) (hgt_le_hull h₁₂)
  refine fillsSpace_of_split2 hQ σ (isCompact_pr hBf h₀₁) (convex_pr _ _ _ _ _ _) ?_ ?_ ?_ ?_
  · rw [← hs]; exact subset_union_left
  · rw [hσ, ← hs]; exact subset_union_right
  · rw [hσ, hs]
  · rw [hσ]
    exact pr_disjoint hBν hνd fun b _ => le_rfl

end GoldbergRevisited
