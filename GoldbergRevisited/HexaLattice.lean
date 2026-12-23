module

public import GoldbergRevisited.HexaPrism
public import GoldbergRevisited.HexaBasic  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Lattice tilings with real data: the covering argument of `Cert.tiles` for any lattice and any cells

Part I's `Cert.tiles` proves covering from volumes for rational certificates. Here the same argument (the method of
the Grünbaum k = 10 entry) for a real lattice basis `b` (`det b ≠ 0`) and any compact cells `K k`:

* `lattice_cover`: if the lattice translates of the cells meet pairwise in null sets and the volumes of the cells
  add up to at least the covolume `|det b|`, the translates cover space. The parts of the translates inside a
  fundamental domain `F0` are almost disjoint with total volume at least `vol F0`, so the closed, lattice-invariant
  union has a null complement, which is open, hence empty.
* `lattice_locFinite`: a bounded set meets only finitely many lattice translates of a bounded set (the integer
  coordinates of a lattice vector are bounded through the inverse of the basis map).
* `null_of_sides`: two sets on the two sides of a plane meet in a null set.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

/-- the lattice vector with integer coordinates `x` -/
noncomputable def latR (b : Fin 3 → Space) (x : Fin 3 → ℤ) : Space := ∑ r, (x r : ℝ) • b r

theorem latR_sub (b : Fin 3 → Space) (x y : Fin 3 → ℤ) : latR b (x - y) = latR b x - latR b y := by
  simp only [latR, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

theorem latR_zero (b : Fin 3 → Space) : latR b 0 = 0 := by simp [latR]

/-- two sets on the two sides of a plane meet in a null set -/
theorem null_of_sides {N : Space} (hN : N ≠ 0) {c : ℝ} {X Y : Set Space}
    (hX : ∀ z ∈ X, inner ℝ N z ≤ c) (hY : ∀ z ∈ Y, c ≤ inner ℝ N z) : volume (X ∩ Y) = 0 := by
  apply measure_mono_null _ (volume_plane hN c)
  rintro z ⟨hx, hy⟩
  exact le_antisymm (hX z hx) (hY z hy)

section Lattice

variable {b : Fin 3 → Space} (hb : rdet (b 0) (b 1) (b 2) ≠ 0)
include hb

/-- the basis map `x ↦ x₀ b₀ + x₁ b₁ + x₂ b₂` as a continuous linear equivalence -/
noncomputable def bE : Space ≃L[ℝ] Space :=
  (LinearMap.equivOfDetNeZero (colMap (b 0) (b 1) (b 2)) (by rw [det_colMap]; exact hb)).toContinuousLinearEquiv

omit hb in
theorem latR_eq_colMap (x : Fin 3 → ℤ) :
    latR b x = colMap (b 0) (b 1) (b 2) (WithLp.toLp 2 fun r => (x r : ℝ)) := by
  simp [latR, colMap_apply, Fin.sum_univ_three]

theorem bE_apply (z : Space) : bE hb z = colMap (b 0) (b 1) (b 2) z := rfl

theorem b_li : LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : bE hb (WithLp.toLp 2 g) = 0 := by
    rw [bE_apply, colMap_apply]
    simpa [Fin.sum_univ_three] using hg
  have h1 := (bE hb).injective (h0.trans (map_zero _).symm)
  have := congrArg (fun z : Space => z i) h1
  simpa using this

/-- the lattice basis -/
noncomputable def bbR : Module.Basis (Fin 3) ℝ Space :=
  basisOfLinearIndependentOfCardEqFinrank (b_li hb) (by simp)

theorem bbR_coe : ⇑(bbR hb) = b := coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- the lattice as an additive subgroup -/
noncomputable abbrev GBR : AddSubgroup Space := (Submodule.span ℤ (range (bbR hb))).toAddSubgroup

theorem mem_GBR {g : Space} : g ∈ GBR hb ↔ ∃ x, g = latR b x := by
  show g ∈ (Submodule.span ℤ (range (bbR hb))).toAddSubgroup ↔ _
  rw [Submodule.span_int_eq_addSubgroupClosure, AddSubgroup.mem_closure_range_iff_of_fintype, bbR_coe]
  simp only [latR, Int.cast_smul_eq_zsmul]

instance : Countable (GBR hb) := by
  have : Function.Surjective (fun x : Fin 3 → ℤ => (⟨latR b x, (mem_GBR hb).mpr ⟨x, rfl⟩⟩ : GBR hb)) := by
    rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ := (mem_GBR hb).mp hg
    exact ⟨x, Subtype.ext hx.symm⟩
  exact this.countable

theorem volume_F0R :
    volume (ZSpan.fundamentalDomain (bbR hb)) = ENNReal.ofReal |rdet (b 0) (b 1) (b 2)| := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (bbR hb) volume), bbR_coe]
  have e := Cert.volume_vadd_parallelepiped 0 b
  rw [zero_vadd] at e
  rw [e]
  congr 2
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, rdet]
  ring

/-- the integer coordinates of a lattice vector are bounded by its norm -/
theorem coeffR_le (x : Fin 3 → ℤ) (r : Fin 3) : |(x r : ℝ)| ≤ ‖((bE hb).symm : Space →L[ℝ] Space)‖ * ‖latR b x‖ := by
  have e : ((bE hb).symm : Space →L[ℝ] Space) (latR b x) = WithLp.toLp 2 fun r => (x r : ℝ) := by
    rw [latR_eq_colMap, ← bE_apply hb]
    simp
  have h1 : |(x r : ℝ)| ≤ ‖(WithLp.toLp 2 fun r => (x r : ℝ) : Space)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 fun r => (x r : ℝ) : Space) r
  rw [← e] at h1
  exact h1.trans (((bE hb).symm : Space →L[ℝ] Space).le_opNorm _)

/-- the lattice vectors of norm at most `K` are finitely many -/
theorem finite_lat_le (K : ℝ) : {x : Fin 3 → ℤ | ‖latR b x‖ ≤ K}.Finite := by
  set M := ‖((bE hb).symm : Space →L[ℝ] Space)‖ * K
  set N : ℤ := ⌈M⌉
  apply (Set.finite_Icc (-fun _ => N) (fun _ => N)).subset
  intro x hx
  have hM : ∀ r, |(x r : ℝ)| ≤ M := fun r =>
    (coeffR_le hb x r).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  constructor
  · intro r
    have h1 := (abs_le.mp (hM r)).1
    have h2 : -(N : ℝ) ≤ (x r : ℝ) := by linarith [Int.le_ceil M]
    show -N ≤ x r
    exact_mod_cast h2
  · intro r
    have h1 := (abs_le.mp (hM r)).2
    have h2 : (x r : ℝ) ≤ N := by linarith [Int.le_ceil M]
    show x r ≤ N
    exact_mod_cast h2

/-- **local finiteness**: a bounded set meets only finitely many lattice translates of a bounded set -/
theorem lattice_locFinite {S B : Set Space} (hS : Bornology.IsBounded S) (hB : Bornology.IsBounded B) :
    {x : Fin 3 → ℤ | ((latR b x +ᵥ S) ∩ B).Nonempty}.Finite := by
  obtain ⟨R1, hR1⟩ := hB.exists_norm_le
  obtain ⟨R2, hR2⟩ := hS.exists_norm_le
  apply (finite_lat_le hb (R1 + R2)).subset
  rintro x ⟨z, hz1, hz2⟩
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz1
  show ‖latR b x‖ ≤ R1 + R2
  have e : latR b x = (latR b x +ᵥ w) - w := by rw [vadd_eq_add]; abel
  rw [e]
  calc ‖(latR b x +ᵥ w) - w‖ ≤ ‖latR b x +ᵥ w‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ R1 + R2 := add_le_add (hR1 _ hz2) (hR2 _ hw)

theorem GBR_locallyFinite {S : Set Space} (hS : IsCompact S) :
    LocallyFinite fun g : GBR hb => (g : Space) +ᵥ S := by
  intro y
  refine ⟨Metric.ball y 1, Metric.ball_mem_nhds y one_pos, ?_⟩
  have hfin := lattice_locFinite hb hS.isBounded (Metric.isBounded_ball (x := y) (r := 1))
  apply Set.Finite.of_finite_image (f := fun g : GBR hb => (g : Space)) _ Subtype.val_injective.injOn
  apply (hfin.image (latR b)).subset
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx⟩ := (mem_GBR hb).mp g.2
  refine ⟨x, ?_, hx.symm⟩
  show ((latR b x +ᵥ S) ∩ Metric.ball y 1).Nonempty
  rw [← hx]
  exact hg

/-- **the covering argument**: if the lattice translates of the compact cells meet pairwise in null sets and the
cells have total volume at least the covolume, the translates cover space -/
theorem lattice_cover {ι : Type} [Fintype ι] (K : ι → Set Space) (hK : ∀ k, IsCompact (K k))
    (hnull : ∀ k k' (x : Fin 3 → ℤ), ¬ (k = k' ∧ x = 0) → volume (K k ∩ (latR b x +ᵥ K k')) = 0)
    (hvol : ENNReal.ofReal |rdet (b 0) (b 1) (b 2)| ≤ ∑ k, volume (K k)) :
    (⋃ k, ⋃ x : Fin 3 → ℤ, latR b x +ᵥ K k) = univ := by
  have hF : IsAddFundamentalDomain (GBR hb) (ZSpan.fundamentalDomain (bbR hb)) volume :=
    ZSpan.isAddFundamentalDomain' (bbR hb) volume
  set F0 := ZSpan.fundamentalDomain (bbR hb)
  set U := ⋃ k, ⋃ g : GBR hb, (g : Space) +ᵥ K k with hUdef
  have hUc : IsClosed U := isClosed_iUnion_of_finite fun k =>
    (GBR_locallyFinite hb (hK k)).isClosed_iUnion fun g => by
      rw [← Set.image_vadd]; exact ((hK k).image (continuous_const.add continuous_id)).isClosed
  have hUm : MeasurableSet U := hUc.measurableSet
  have htrans : ∀ k k' (x x' : Fin 3 → ℤ), ¬ (k = k' ∧ x = x') →
      volume ((latR b x +ᵥ K k) ∩ (latR b x' +ᵥ K k')) = 0 := by
    intro k k' x x' hne
    have e : (latR b x +ᵥ K k) ∩ (latR b x' +ᵥ K k') = latR b x +ᵥ (K k ∩ (latR b (x' - x) +ᵥ K k')) := by
      rw [Set.vadd_set_inter, vadd_vadd, latR_sub, add_sub_cancel]
    rw [e, measure_vadd]
    apply hnull
    rintro ⟨rfl, h0⟩
    exact hne ⟨rfl, (sub_eq_zero.mp h0).symm⟩
  have hnullG : ∀ p q : ι × GBR hb, p ≠ q →
      volume (((p.2 : Space) +ᵥ K p.1) ∩ ((q.2 : Space) +ᵥ K q.1)) = 0 := by
    rintro ⟨k, g⟩ ⟨k', g'⟩ hpq
    obtain ⟨x, hx⟩ := (mem_GBR hb).mp g.2
    obtain ⟨x', hx'⟩ := (mem_GBR hb).mp g'.2
    simp only
    rw [hx, hx']
    apply htrans
    rintro ⟨rfl, rfl⟩
    exact hpq (Prod.ext rfl (Subtype.ext (hx.trans hx'.symm)))
  have hpieces : volume (⋃ p : ι × GBR hb, ((p.2 : Space) +ᵥ K p.1) ∩ F0) = ∑ k, volume (K k) := by
    rw [measure_iUnion₀]
    · rw [show (∑' p : ι × GBR hb, volume (((p.2 : Space) +ᵥ K p.1) ∩ F0)) =
          ∑' k, ∑' g : GBR hb, volume (((g : Space) +ᵥ K k) ∩ F0) from
          ENNReal.tsum_prod (f := fun k (g : GBR hb) => volume (((g : Space) +ᵥ K k) ∩ F0)),
        tsum_fintype]
      congr 1
      funext k
      exact (hF.measure_eq_tsum (K k)).symm
    · intro p q hpq
      apply measure_mono_null (t := ((p.2 : Space) +ᵥ K p.1) ∩ ((q.2 : Space) +ᵥ K q.1))
      · intro z hz; exact ⟨hz.1.1, hz.2.1⟩
      · exact hnullG p q hpq
    · intro p
      exact (((hK p.1).isClosed.measurableSet).const_vadd _).nullMeasurableSet.inter hF.nullMeasurableSet
  have hsum : volume F0 ≤ ∑ k, volume (K k) := by rw [volume_F0R hb]; exact hvol
  have hF0fin : volume F0 ≠ ⊤ := by rw [volume_F0R hb]; exact ENNReal.ofReal_ne_top
  have hsub : (⋃ p : ι × GBR hb, ((p.2 : Space) +ᵥ K p.1) ∩ F0) ⊆ F0 ∩ U := by
    intro z hz
    obtain ⟨⟨k, g⟩, hg1, hg2⟩ := mem_iUnion.mp hz
    exact ⟨hg2, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨g, hg1⟩⟩⟩
  have hge : volume F0 ≤ volume (F0 ∩ U) := hsum.trans (hpieces.symm.le.trans (measure_mono hsub))
  have hdiff : volume (F0 \ U) = 0 := by
    have e := measure_inter_add_sdiff (μ := volume) F0 hUm
    have heq : volume (F0 ∩ U) = volume F0 := le_antisymm (measure_mono inter_subset_left) hge
    rw [heq] at e
    exact (ENNReal.add_right_inj hF0fin).mp (e.trans (add_zero _).symm)
  have hinv : ∀ g : GBR hb, g +ᵥ Uᶜ = Uᶜ := by
    intro g
    have hgU : (g : Space) +ᵥ U = U := by
      rw [hUdef, Set.vadd_set_iUnion]
      ext z
      simp only [Set.vadd_set_iUnion, mem_iUnion, vadd_vadd]
      constructor
      · rintro ⟨k, j, hz⟩; exact ⟨k, g + j, by simpa using hz⟩
      · rintro ⟨k, j, hz⟩; exact ⟨k, -g + j, by simpa using hz⟩
    show (g : Space) +ᵥ Uᶜ = Uᶜ
    rw [Set.vadd_set_compl, hgU]
  have hV0 : volume Uᶜ = 0 :=
    hF.measure_zero_of_invariant Uᶜ hinv (by rw [inter_comm, ← Set.sdiff_eq]; exact hdiff)
  have hVe : Uᶜ = ∅ := (hUc.isOpen_compl.measure_eq_zero_iff volume).mp hV0
  have hU : U = univ := compl_empty_iff.mp hVe
  ext z
  simp only [mem_iUnion, mem_univ, iff_true]
  have hz : z ∈ U := hU ▸ mem_univ z
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  obtain ⟨g, hg⟩ := mem_iUnion.mp hk
  obtain ⟨x, hx⟩ := (mem_GBR hb).mp g.2
  exact ⟨k, x, by rw [← hx]; exact hg⟩


end Lattice

/-- an isometry of space preserves volume -/
theorem volume_isometry_image (g : Space ≃ᵃⁱ[ℝ] Space) (S : Set Space) : volume (g '' S) = volume S := by
  have hlin : MeasurePreserving (fun x : Space => g.linearIsometryEquiv x + g 0) volume volume :=
    (measurePreserving_add_right volume (g 0)).comp g.linearIsometryEquiv.measurePreserving
  have hfun : (fun x : Space => g.linearIsometryEquiv x + g 0) = g := by
    funext x
    have := g.map_vadd 0 x
    simpa [vadd_eq_add] using this.symm
  rw [hfun] at hlin
  set e : Space ≃ᵐ Space := g.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := hlin
  have h1 : (g : Space → Space) '' S = ⇑e.symm ⁻¹' S := e.image_eq_preimage_symm S
  rw [h1]
  exact he.symm.measure_preimage_equiv S

/-- **a tiling from lattice cells**: if the isometric copies `g k '' P` and their lattice translates meet
pairwise in null sets and the copies have total volume at least the covolume, the copies followed by the lattice
translations tile space -/
theorem tiling_of_cells {ι : Type} [Fintype ι] {b : Fin 3 → Space} (hb : rdet (b 0) (b 1) (b 2) ≠ 0) {P : Set Space}
    (hPc : IsCompact P) (hPv : Convex ℝ P) (g : ι → Space ≃ᵃⁱ[ℝ] Space)
    (hnull : ∀ k k' (x : Fin 3 → ℤ), ¬ (k = k' ∧ x = 0) → volume (g k '' P ∩ (latR b x +ᵥ g k' '' P)) = 0)
    (hvol : ENNReal.ofReal |rdet (b 0) (b 1) (b 2)| ≤ ∑ k, volume (g k '' P)) :
    IsTiling P (fun p : ι × (Fin 3 → ℤ) => (g p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR b p.2))) := by
  have himg : ∀ p : ι × (Fin 3 → ℤ),
      ((g p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR b p.2))) '' P = latR b p.2 +ᵥ g p.1 '' P := by
    intro p
    rw [AffineIsometryEquiv.coe_trans, Set.image_comp]
    ext z
    simp only [Set.mem_image, Set.mem_vadd_set, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
  have hcov := lattice_cover hb (fun k => g k '' P) (fun k => hPc.image (g k).continuous) hnull hvol
  have htrans : ∀ k k' (x x' : Fin 3 → ℤ), ¬ (k = k' ∧ x = x') →
      volume ((latR b x +ᵥ g k '' P) ∩ (latR b x' +ᵥ g k' '' P)) = 0 := by
    intro k k' x x' hne
    have e : (latR b x +ᵥ g k '' P) ∩ (latR b x' +ᵥ g k' '' P) =
        latR b x +ᵥ (g k '' P ∩ (latR b (x' - x) +ᵥ g k' '' P)) := by
      rw [Set.vadd_set_inter, vadd_vadd, latR_sub, add_sub_cancel]
    rw [e, measure_vadd]
    apply hnull
    rintro ⟨rfl, h0⟩
    exact hne ⟨rfl, (sub_eq_zero.mp h0).symm⟩
  refine ⟨⟨hPc, hPv, ?_⟩, inferInstance, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, 0 < volume (g k '' P) := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      have h0 : ∑ k, volume (g k '' P) = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hne k) bot_le
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hvol
      exact hb (abs_nonpos_iff.mp hvol)
    have hconv : Convex ℝ (g k '' P) := hPv.affine_image (g k).toAffineEquiv.toAffineMap
    have hi := Cert.interior_nonempty_of_volume_pos hconv hk
    rw [← AffineIsometryEquiv.coe_toHomeomorph, ← Homeomorph.image_interior] at hi
    exact hi.of_image
  · ext z
    simp only [himg, mem_iUnion, mem_univ, iff_true, Prod.exists]
    have hz : z ∈ ⋃ k, ⋃ x : Fin 3 → ℤ, latR b x +ᵥ g k '' P := hcov ▸ mem_univ z
    simp only [mem_iUnion] at hz
    exact hz
  · rintro ⟨k, x⟩ ⟨k', x'⟩ hne
    dsimp only
    rw [himg (k, x), himg (k', x')]
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    apply interior_eq_empty_of_null
    exact htrans k k' x x' (fun ⟨h1, h2⟩ => hne (by rw [h1, h2]))
  · intro B hB
    have hS : Bornology.IsBounded (⋃ k, g k '' P) :=
      (isCompact_iUnion fun k => hPc.image (g k).continuous).isBounded
    apply ((Set.finite_univ (α := ι)).prod (lattice_locFinite hb hS hB)).subset
    rintro ⟨k, x⟩ ⟨z, hz1, hz2⟩
    rw [himg (k, x)] at hz1
    refine ⟨Set.mem_univ _, z, ?_, hz2⟩
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz1
    exact Set.vadd_mem_vadd_set (mem_iUnion.mpr ⟨k, hw⟩)

end GoldbergRevisited
