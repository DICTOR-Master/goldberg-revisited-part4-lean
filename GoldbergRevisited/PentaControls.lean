module

public import GoldbergRevisited.PentaColumns
public import GoldbergRevisited.P4TruncOct  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Negative controls for the prism certificate, the split lemma, the clipping lemma and the slicing lemma

* `prismPerturbed`: the standard prism with the corner `e₃` moved to `(0, 0, 11/10)`: the separation check fails
  (`prismPerturbed_sep_fails`) and the whole check fails (`prismPerturbed_check_fails`);
  `checks/NegControlPrism.lean` claims `check = true` and is rejected.
* Split lemma, disjointness hypothesis: `split_dup_not_tiling`: cutting each copy of a tiling into "two pieces" that
  are the same piece (`τ = ![id, id]`: the covering and inclusion hypotheses hold, the disjointness hypothesis does
  not) never gives a tiling.
* Clipping lemma, crossing-point hypothesis: `clip_needs_crossings`: for `S = {0}`, `T = {(2, 0, 0)}`, `f = x`,
  `c = 1` and `K = {0}` (which contains `S` but not the crossing point `(1, 0, 0)`) the conclusion fails;
  `checks/NegControlClip.lean` tries to apply the lemma there and is rejected.
* Slicing lemma, order hypothesis: `tp_slice_needs_order`: with heights `0 ≤ 2 ≰ 1` the two pieces do not make up
  the truncated prism (the corner `(0, 0, 2)` sticks out); `checks/NegControlSlice.lean` tries to apply the lemma
  there and is rejected.
-/

namespace GoldbergRevisited

open Set

/-! ## The prism certificate -/

/-- the standard prism with the corner `e₃` moved to `(0, 0, 11/10)` -/
def prismPerturbed : Cert :=
  { prismCert with corners := [![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 11 / 10], ![1, 0, 1], ![0, 1, 1]] }

/-- **negative control**: the perturbed copies overlap their lattice translates (the separation check fails) -/
theorem prismPerturbed_sep_fails : prismPerturbed.sepOK = false := by decide +kernel

theorem prismPerturbed_check_fails : prismPerturbed.check = false := by decide +kernel

/-! ## The split lemma needs disjoint interiors -/

/-- **negative control for the split lemma**: two identical pieces in every copy of a tiling of a convex body are
never a tiling (the copies `(i, 0)` and `(i, 1)` coincide and have non-empty interior) -/
theorem split_dup_not_tiling {ι : Type} [Nonempty ι] {Q : Set Space} {g : ι → Space ≃ᵃⁱ[ℝ] Space}
    (hg : IsTiling Q g) :
    ¬ IsTiling Q (fun p : ι × Fin 2 =>
      ((![AffineIsometryEquiv.refl ℝ Space, AffineIsometryEquiv.refl ℝ Space] : Fin 2 → Space ≃ᵃⁱ[ℝ] Space)
        p.2).trans (g p.1)) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hd := h.2.2.2.1 (i := (i, 0)) (j := (i, 1)) (by simp)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, AffineIsometryEquiv.refl_trans] at hd
  have hne : (interior (g i '' Q)).Nonempty := by
    rw [interior_isometry_image]; exact hg.1.2.2.image _
  exact hne.ne_empty (disjoint_self.mp hd)

/-! ## The clipping lemma needs the crossing points -/

/-- **negative control for the clipping lemma**: the part `x ≤ 1` of the segment from `0` to `(2, 0, 0)` is not
inside `{0}`, although `{0}` contains `0`; the crossing point `(1, 0, 0)` is missing from `{0}` -/
theorem clip_needs_crossings :
    ¬ (convexHull ℝ ({0} ∪ {!₂[2, 0, 0]}) ∩ {z : Space | inner ℝ !₂[1, 0, 0] z ≤ 1} ⊆ {0}) := by
  intro h
  have hmem : (!₂[1, 0, 0] : Space) ∈ convexHull ℝ ({0} ∪ {!₂[2, 0, 0]}) ∩ {z : Space | inner ℝ !₂[1, 0, 0] z ≤ 1} := by
    refine ⟨?_, ?_⟩
    · have := (convex_convexHull ℝ ({0} ∪ {!₂[2, 0, 0]} : Set Space))
        (subset_convexHull ℝ _ (Or.inl rfl)) (subset_convexHull ℝ _ (Or.inr rfl))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1
      ext j; fin_cases j <;> simp
    · simp only [mem_ofPred_eq, inner3]; simp
  have h0 := h hmem
  have := congrArg (fun z : Space => z 0) (mem_singleton_iff.mp h0)
  simp at this

/-! ## The slicing lemma needs the order of the heights -/

/-- the standard frame: the triangle `0, e₁, e₂` and the lateral direction `e₃` -/
def oStd : Fin 3 → Space := ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0]]

/-- **negative control for the slicing lemma**: with heights `0`, `2`, `1` (not in order) the two pieces are not the
truncated prism between `0` and `1` -/
theorem tp_slice_needs_order :
    tp oStd !₂[0, 0, 1] (fun _ => 0) (fun _ => 1) ≠
      tp oStd !₂[0, 0, 1] (fun _ => 0) (fun _ => 2) ∪ tp oStd !₂[0, 0, 1] (fun _ => 2) (fun _ => 1) := by
  intro h
  have hmem : oStd 0 + (fun _ => (2 : ℝ)) 0 • (!₂[0, 0, 1] : Space) ∈
      tp oStd !₂[0, 0, 1] (fun _ => 0) (fun _ => 1) := by
    rw [h]; exact Or.inl (upper_mem_tp _ _ _ _ 0)
  obtain ⟨a, b, t, ⟨_, _, _, _, h2⟩, he⟩ := tp_sub (fun _ => zero_le_one) hmem
  have := congrArg (fun z : Space => z 2) he
  simp [oStd, fr, lo] at this h2
  linarith

end GoldbergRevisited
