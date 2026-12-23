module

public import GoldbergRevisited.HexaXVI
public import GoldbergRevisited.HexaWedge
public import GoldbergRevisited.HexaCertIX  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Halves by an involution; Goldberg's 6-XVII (half of the clam): every member fills space

* `fillsSpace_half`: if `Q` fills space, an isometric involution `σ` maps `Q` to itself and reverses a linear
  functional `f` about the level `c`, and the piece `P ⊆ Q` is exactly the part `f ≤ c` of `Q` (it lies in that half,
  and contains it: the clipping lemma), then `P` fills space (the two halves `P`, `σ P` fill `Q`; Part I's split
  lemma). This is Part I's 5-XI argument, as a lemma.
* 6-XVII (M. Goldberg, Several new space-filling polyhedra, Geom. Dedicata 5 (1976) §3; On the space-filling
  hexahedra, Geom. Dedicata 6 (1977) §9): the clam `L₁ (-1, 0, 0)`, `L₂ (1, 0, 0)`, `A (0, 1, 1)`, `c₁ (0, 0, 1/2)`,
  `c₂ (0, 1/2, 0)` (6-XVI, which fills space) is cut through its axis `x = 0, y = z` by the plane with normal
  `(1, t, -t)`, `t > 0`; the half-turn `(x, y, z) ↦ (-x, z, y)` about the axis maps the clam to itself and exchanges
  the halves. The crossing points of the six edges `[s, t]` are corners of the piece or the point `(0, 1/4, 1/4)`
  (one quarter of the way from the origin to `A`).
-/

namespace GoldbergRevisited

open Set

/-- **a half cut off by a reversing involution fills space** -/
theorem fillsSpace_half {Q P : Set Space} (hQ : FillsSpace Q) (hPc : IsCompact P) (hPv : Convex ℝ P)
    (σ : Space ≃ᵃⁱ[ℝ] Space) {N : Space} (hN : N ≠ 0) (c : ℝ) (hPQ : P ⊆ Q) (hσQ : σ '' Q = Q)
    (hσσ : ∀ z, σ (σ z) = z) (hfσ : ∀ z, inner ℝ N (σ z) = 2 * c - inner ℝ N z)
    (hPf : ∀ z ∈ P, inner ℝ N z ≤ c) (hclip : Q ∩ {z | inner ℝ N z ≤ c} ⊆ P) : FillsSpace P := by
  refine fillsSpace_of_split2 hQ σ hPc hPv hPQ ?_ ?_ ?_
  · rw [← hσQ]; exact image_mono hPQ
  · intro z hz
    rcases le_or_gt (inner ℝ N z) c with hzc | hzc
    · exact Or.inl (hclip ⟨hz, hzc⟩)
    · right
      refine ⟨σ z, hclip ⟨?_, ?_⟩, hσσ z⟩
      · rw [← hσQ]; exact mem_image_of_mem _ hz
      · simp only [mem_ofPred_eq]; rw [hfσ]; linarith
  · refine disjoint_interior_of_sides hN (c := c) hPf ?_
    rintro _ ⟨w, hw, rfl⟩
    have := hPf w hw
    show c ≤ inner ℝ N (σ w)
    rw [hfσ]; linarith

/-- the half-turn about the axis `x = 0, y = z` of the clam -/
def clamTurn : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

theorem clamTurn_ortho : OrthoR clamTurn := by simp only [OrthoR, clamTurn]; norm_num

/-- **every member of Goldberg's 6-XVII fills space** (`t > 0`) -/
theorem goldberg6XVII_fillsSpace {t : ℝ} (ht : 0 < t) : FillsSpace (goldberg6XVII t) := by
  have ht2 : t + 2 ≠ 0 := by linarith
  set σ := isoR clamTurn clamTurn_ortho 0
  set N : Space := !₂[-1, -t, t]
  set L₁ : Space := !₂[-1, 0, 0]
  set L₂ : Space := !₂[1, 0, 0]
  set A : Space := !₂[0, 1, 1]
  set c₁ : Space := !₂[0, 0, 1 / 2]
  set c₂ : Space := !₂[0, 1 / 2, 0]
  set O : Space := !₂[0, 0, 0]
  set Pp : Space := !₂[t / (t + 2), 0, 1 / (t + 2)]
  set Qq : Space := !₂[-t / (t + 2), 1 / (t + 2), 0]
  have hf := isLinearMap_inner N
  have fz : ∀ z : Space, inner ℝ N z = -z 0 - t * z 1 + t * z 2 := by intro z; rw [inner3]; simp [N]; ring
  have hQ : goldberg6XVI = convexHull ℝ ({L₂, A, c₂} ∪ {L₁, c₁}) := by
    rw [goldberg6XVI]; congr 1; ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have hP : goldberg6XVII t = convexHull ℝ {L₂, O, Pp, c₂, Qq, A} := rfl
  have hQv : Convex ℝ goldberg6XVI := convex_convexHull ℝ _
  have hPv : Convex ℝ (goldberg6XVII t) := convex_convexHull ℝ _
  have qm : ∀ v ∈ ({L₂, A, c₂, L₁, c₁} : Set Space), v ∈ goldberg6XVI := by
    intro v hv; rw [hQ]; apply subset_convexHull; simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
  have pm : ∀ v ∈ ({L₂, O, Pp, c₂, Qq, A} : Set Space), v ∈ goldberg6XVII t := fun v hv =>
    subset_convexHull ℝ _ hv
  refine fillsSpace_half goldberg6XVI_fillsSpace (by rw [hP]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    hPv σ (N := N) (by intro h; have := congrArg (fun z : Space => z 0) h; simp [N] at this) 0 ?_ ?_ ?_ ?_ ?_ ?_
  · -- the piece lies in the clam
    rw [hP]
    refine convexHull_min ?_ hQv
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact qm _ (by simp)
    · have := hQv (qm L₂ (by simp)) (qm L₁ (by simp)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [O, L₁, L₂] <;> ring
    · have := hQv (qm L₂ (by simp)) (qm c₁ (by simp)) (by positivity : (0 : ℝ) ≤ t / (t + 2))
        (by positivity : (0 : ℝ) ≤ 2 / (t + 2)) (by field_simp)
      convert this using 1; ext j; fin_cases j <;> simp [Pp, L₂, c₁] <;> field_simp <;> ring
    · exact qm _ (by simp)
    · have := hQv (qm c₂ (by simp)) (qm L₁ (by simp)) (by positivity : (0 : ℝ) ≤ 2 / (t + 2))
        (by positivity : (0 : ℝ) ≤ t / (t + 2)) (by field_simp; ring)
      convert this using 1; ext j; fin_cases j <;> simp [Qq, c₂, L₁] <;> field_simp <;> ring
    · exact qm _ (by simp)
  · -- the half-turn maps the clam to itself
    rw [goldberg6XVI, image_hull]
    congr 1
    simp only [image_insert_eq, image_singleton]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    have e1 : σ !₂[-1, 0, 0] = !₂[1, 0, 0] := by ext j; fin_cases j <;> simp [σ, isoR_coord, clamTurn]
    have e2 : σ !₂[1, 0, 0] = !₂[-1, 0, 0] := by ext j; fin_cases j <;> simp [σ, isoR_coord, clamTurn]
    have e3 : σ !₂[0, 1, 1] = !₂[0, 1, 1] := by ext j; fin_cases j <;> simp [σ, isoR_coord, clamTurn]
    have e4 : σ !₂[0, 0, 1 / 2] = !₂[0, 1 / 2, 0] := by ext j; fin_cases j <;> simp [σ, isoR_coord, clamTurn]
    have e5 : σ !₂[0, 1 / 2, 0] = !₂[0, 0, 1 / 2] := by ext j; fin_cases j <;> simp [σ, isoR_coord, clamTurn]
    rw [e1, e2, e3, e4, e5]
    tauto
  · intro z; ext j; fin_cases j <;> simp [σ, isoR_coord, clamTurn]
  · intro z; rw [fz, fz]; simp [σ, isoR_coord, clamTurn]; ring
  · -- the piece lies in the half `f ≤ 0`
    intro z hz
    rw [hP] at hz
    refine hull_inner_le ?_ z hz
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [fz] <;>
      simp [L₂, O, Pp, c₂, Qq, A] <;> field_simp <;> nlinarith
  · -- the clipping lemma
    rw [hQ]
    have fL₁ : inner ℝ N L₁ = 1 := by rw [fz]; simp [L₁]
    have fL₂ : inner ℝ N L₂ = -1 := by rw [fz]; simp [L₂]
    have fA : inner ℝ N A = 0 := by rw [fz]; simp [A]
    have fc₁ : inner ℝ N c₁ = t / 2 := by rw [fz]; simp [c₁]; ring
    have fc₂ : inner ℝ N c₂ = -t / 2 := by rw [fz]; simp [c₂]; ring
    have fO : inner ℝ N O = 0 := by rw [fz]; simp [O]
    have fPp : inner ℝ N Pp = 0 := by rw [fz]; simp [Pp]; field_simp; ring
    have fQq : inner ℝ N Qq = 0 := by rw [fz]; simp [Qq]; field_simp; ring
    have fM : inner ℝ N !₂[0, 1 / 4, 1 / 4] = 0 := by rw [fz]; simp
    have pM : (!₂[0, 1 / 4, 1 / 4] : Space) ∈ goldberg6XVII t := by
      have := hPv (pm A (by simp)) (pm O (by simp)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
      convert this using 1; ext j; fin_cases j <;> simp [A, O] <;> norm_num
    refine clip_subset hf hPv ?_ ?_ ?_
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨pm _ (by simp), by rw [fL₂]; norm_num⟩
      · exact ⟨pm _ (by simp), by rw [fA]⟩
      · exact ⟨pm _ (by simp), by rw [fc₂]; linarith⟩
    · intro s hs
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · rw [fL₁]; norm_num
      · rw [fc₁]; positivity
    · intro s hs u hu
      simp only [mem_insert_iff, mem_singleton_iff] at hs hu
      rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl
      · rw [cross_eq_of hf (by rw [fL₂, fL₁]; norm_num) (1 / 2)
          (by ext j; fin_cases j <;> simp [O, L₁, L₂] <;> norm_num) fO]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fL₂, fc₁]; linarith) (2 / (t + 2))
          (by ext j; fin_cases j <;> simp [Pp, L₂, c₁] <;> field_simp <;> ring) fPp]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fA, fL₁]; norm_num) 0 (by simp) fA]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fA, fc₁]; positivity) 0 (by simp) fA]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fc₂, fL₁]; linarith) (t / (t + 2))
          (by ext j; fin_cases j <;> simp [Qq, c₂, L₁] <;> field_simp <;> ring) fQq]
        exact pm _ (by simp)
      · rw [cross_eq_of hf (by rw [fc₂, fc₁]; linarith) (1 / 2)
          (by ext j; fin_cases j <;> simp [c₂, c₁] <;> norm_num) fM]
        exact pM

end GoldbergRevisited
