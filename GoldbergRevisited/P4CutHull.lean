module

public import Mathlib
public import GoldbergRevisited.P4Hex2Incl  -- lane import (scripts/chain_tail.py)

@[expose] public section

/-!
# A convex hull cut by a half-space

For a finite set `s` of points and a linear form `f`, the part `f ≤ d` of the convex hull of `s` is the convex hull of the
points of `s` with `f ≤ d` together with the points where the segments from a point of `s` with `f ≤ d` to a point of `s`
with `f > d` cross the plane `f = d` (`convexHull_inter_halfSpace`). The weights are explicit: with
`D = ∑ w_b (d - f b)` over the kept points and `E = ∑ w_a (f a - d)` over the others, `E ≤ D`, a kept point `b` keeps the
weight `w_b (1 - E / D)` and the crossing point of `[b, a]` gets `w_a w_b (f a - f b) / D`.
-/

namespace GoldbergRevisited

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- the point of the segment `[b, a]` on the plane `f = d` -/
noncomputable def cutPt (f : V →ₗ[ℝ] ℝ) (d : ℝ) (b a : V) : V := ((f a - d) / (f a - f b)) • b + ((d - f b) / (f a - f b)) • a

/-- the corners of the cut: the kept points and the crossing points -/
def cutSet (s : Finset V) (f : V →ₗ[ℝ] ℝ) (d : ℝ) : Set V :=
  {b | b ∈ s ∧ f b ≤ d} ∪ {c | ∃ b ∈ s, ∃ a ∈ s, f b ≤ d ∧ d < f a ∧ c = cutPt f d b a}

theorem cutPt_mem (f : V →ₗ[ℝ] ℝ) (d : ℝ) {b a : V} (hb : f b ≤ d) (ha : d < f a) :
    cutPt f d b a ∈ segment ℝ b a ∧ f (cutPt f d b a) = d := by
  have hne : f a - f b ≠ 0 := by linarith
  have hpos : 0 < f a - f b := by linarith
  refine ⟨⟨_, _, div_nonneg (by linarith) hpos.le, div_nonneg (by linarith) hpos.le, ?_, rfl⟩, ?_⟩
  · field_simp; ring
  · simp only [cutPt, map_add, map_smul, smul_eq_mul]
    field_simp; ring

theorem convexHull_inter_halfSpace (s : Finset V) (f : V →ₗ[ℝ] ℝ) (d : ℝ) :
    convexHull ℝ (s : Set V) ∩ {z | f z ≤ d} = convexHull ℝ (cutSet s f d) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hfx⟩
    rw [Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := hx
    change f (∑ y ∈ s, w y • y) ≤ d at hfx
    simp only [map_sum, map_smul, smul_eq_mul] at hfx
    have hsplit : ∀ g : V → ℝ, ∑ y ∈ s.filter (fun y => f y ≤ d), g y + ∑ y ∈ s.filter (fun y => ¬ f y ≤ d), g y = ∑ y ∈ s, g y :=
      fun g => Finset.sum_filter_add_sum_filter_not s _ g
    have hsplitV : ∑ y ∈ s.filter (fun y => f y ≤ d), w y • y + ∑ y ∈ s.filter (fun y => ¬ f y ≤ d), w y • y = ∑ y ∈ s, w y • y :=
      Finset.sum_filter_add_sum_filter_not s _ _
    have hBm : ∀ b ∈ s.filter (fun y => f y ≤ d), b ∈ s ∧ f b ≤ d := fun b hb => Finset.mem_filter.1 hb
    have hAm : ∀ a ∈ s.filter (fun y => ¬ f y ≤ d), a ∈ s ∧ d < f a := fun a ha =>
      ⟨(Finset.mem_filter.1 ha).1, not_le.1 (Finset.mem_filter.1 ha).2⟩
    have hD0 : 0 ≤ ∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b) :=
      Finset.sum_nonneg fun b hb => mul_nonneg (hw0 b (hBm b hb).1) (by linarith [(hBm b hb).2])
    have hE0 : ∀ a ∈ s.filter (fun y => ¬ f y ≤ d), 0 ≤ w a * (f a - d) :=
      fun a ha => mul_nonneg (hw0 a (hAm a ha).1) (by linarith [(hAm a ha).2])
    have hED : ∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * (f a - d) ≤ ∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b) := by
      have h1 := hsplit (fun y => w y * (d - f y))
      have h2 : ∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * (d - f a) = -∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * (f a - d) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
      have h3 : ∑ y ∈ s, w y * (d - f y) = d - ∑ y ∈ s, w y * f y := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      linarith
    have hT : Convex ℝ (convexHull ℝ (cutSet s f d)) := convex_convexHull ℝ _
    have hBT : ∀ b ∈ s.filter (fun y => f y ≤ d), b ∈ convexHull ℝ (cutSet s f d) :=
      fun b hb => subset_convexHull ℝ _ (Or.inl (hBm b hb))
    rcases hD0.eq_or_lt with hD | hD
    · -- no weight above the plane
      have hA0 : ∀ a ∈ s.filter (fun y => ¬ f y ≤ d), w a = 0 := by
        intro a ha
        have hz : ∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * (f a - d) = 0 :=
          le_antisymm (by linarith) (Finset.sum_nonneg hE0)
        have := (Finset.sum_eq_zero_iff_of_nonneg hE0).1 hz a ha
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · linarith [(hAm a ha).2]
      have hAv : ∑ y ∈ s.filter (fun y => ¬ f y ≤ d), w y • y = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hA0 a ha, zero_smul]
      have hAw : ∑ y ∈ s.filter (fun y => ¬ f y ≤ d), w y = 0 := Finset.sum_eq_zero hA0
      rw [← hsplitV, hAv, add_zero]
      exact hT.sum_mem (fun b hb => hw0 b (hBm b hb).1) (by have := hsplit w; linarith) hBT
    · -- the general case
      have hDne : (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b)) ≠ 0 := hD.ne'
      have hW := hsplit w
      have key : ∑ b ∈ s.filter (fun y => f y ≤ d), ∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * w b * (f a - f b) =
          (∑ b ∈ s.filter (fun y => f y ≤ d), w b) * (∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * (f a - d)) +
          (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b)) * (∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      have keyV : ∑ b ∈ s.filter (fun y => f y ≤ d), ∑ a ∈ s.filter (fun y => ¬ f y ≤ d),
          (w a * w b * (f a - f b) / (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b))) • cutPt f d b a =
          ((∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * (f a - d)) / (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b))) •
            ∑ b ∈ s.filter (fun y => f y ≤ d), w b • b + ∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a • a := by
        have e1 : ∀ b ∈ s.filter (fun y => f y ≤ d), ∑ a ∈ s.filter (fun y => ¬ f y ≤ d),
            (w a * w b * (f a - f b) / (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b))) • cutPt f d b a =
            (((∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * (f a - d)) / (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b))) * w b) • b +
            (w b * (d - f b) / (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b))) • ∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a • a := by
          intro b hb
          rw [Finset.sum_div, Finset.sum_mul, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hne : f a - f b ≠ 0 := by linarith [(hAm a ha).2, (hBm b hb).2]
          rw [cutPt, smul_add, smul_smul, smul_smul, smul_smul]
          congr 1 <;> congr 1 <;> field_simp
        rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_div, div_self hDne, one_smul,
          Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun b _ => by rw [smul_smul]
      have hmem := hT.sum_mem (t := (s.filter (fun y => f y ≤ d)).disjSum
          ((s.filter (fun y => f y ≤ d)) ×ˢ (s.filter (fun y => ¬ f y ≤ d))))
        (w := Sum.elim (fun b => w b * (1 - (∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * (f a - d)) / (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b))))
          (fun ba : V × V => w ba.2 * w ba.1 * (f ba.2 - f ba.1) / (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b))))
        (z := Sum.elim id (fun ba : V × V => cutPt f d ba.1 ba.2)) ?_ ?_ ?_
      · rw [Finset.sum_disjSum, Finset.sum_product] at hmem
        simp only [Sum.elim_inl, Sum.elim_inr, id] at hmem
        rw [keyV] at hmem
        rw [← hsplitV]
        convert hmem using 1
        rw [← add_assoc]
        congr 1
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_smul, ← add_smul]
        congr 1; ring
      · intro i hi
        rcases Finset.mem_disjSum.1 hi with ⟨b, hb, rfl⟩ | ⟨ba, hba, rfl⟩
        · simp only [Sum.elim_inl]
          exact mul_nonneg (hw0 b (hBm b hb).1) (sub_nonneg.2 ((div_le_one hD).2 hED))
        · simp only [Sum.elim_inr]
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hba
          exact div_nonneg (mul_nonneg (mul_nonneg (hw0 _ (hAm _ h2).1) (hw0 _ (hBm _ h1).1))
            (by linarith [(hAm _ h2).2, (hBm _ h1).2])) hD.le
      · rw [Finset.sum_disjSum, Finset.sum_product]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← Finset.sum_mul]
        have : ∑ b ∈ s.filter (fun y => f y ≤ d), ∑ a ∈ s.filter (fun y => ¬ f y ≤ d),
            w a * w b * (f a - f b) / (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b)) =
            (∑ b ∈ s.filter (fun y => f y ≤ d), ∑ a ∈ s.filter (fun y => ¬ f y ≤ d), w a * w b * (f a - f b)) /
              (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b)) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_div]
        rw [this, key]
        have h1 := hW.trans hw1
        field_simp
        linear_combination (∑ b ∈ s.filter (fun y => f y ≤ d), w b * (d - f b)) * h1
      · intro i hi
        rcases Finset.mem_disjSum.1 hi with ⟨b, hb, rfl⟩ | ⟨ba, hba, rfl⟩
        · exact hBT b hb
        · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hba
          exact subset_convexHull ℝ _ (Or.inr ⟨_, (hBm _ h1).1, _, (hAm _ h2).1, (hBm _ h1).2, (hAm _ h2).2, rfl⟩)
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_halfSpace_le f.isLinear d))
    rintro x (⟨hx, hfx⟩ | ⟨b, hb, a, ha, hfb, hfa, rfl⟩)
    · exact ⟨subset_convexHull ℝ _ hx, hfx⟩
    · obtain ⟨hseg, hf⟩ := cutPt_mem f d hfb hfa
      exact ⟨segment_subset_convexHull hb ha hseg, hf.le⟩

end GoldbergRevisited
