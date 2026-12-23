module

public import GoldbergRevisited.HexaLattice
public import GoldbergRevisited.Split  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Prisms over centrally symmetric hexagons: the lattice tiling for all parameters

A convex, centrally symmetric hexagon with consecutive edge vectors `f₁, f₂, f₃` tiles the plane by the
translations `f₁ + f₂`, `f₂ + f₃`; a prism over it with parallel ends and lateral vector `d` tiles space by the
lattice spanned by `f₁ + f₂`, `f₂ + f₃`, `d`. In linear coordinates (`φᵢ = ⟪Nᵢ, ·⟫`) the hexagonal prism is the
intersection of four slabs of width 1: `|φᵢ - cᵢ| ≤ 1/2`; on the lattice basis the `φᵢ` take the values
`φ₁ = (a, 1, 0)`, `φ₂ = (u, u - 1, 0)`, `φ₃ = (1, β, 0)`, `φ₄ = (0, 0, 1)` with `a ≥ 0` and `0 ≤ u ≤ 1` (convexity).

* `hex_int`: for integers `(x₀, x₁) ≠ 0` one of `|a x₀ + x₁|`, `|u x₀ + (u - 1) x₁|`, `|x₀ + β x₁|` is at least 1 (cases
  on the signs of `x₀`, `x₁`).
* `gap_null`: sets in a slab of width 1 and their translate by a vector moving the slab by at least 1 meet in a null
  set.
* `slab_lattice_null`: any two sets inside the four slabs, the second translated by a non-zero lattice vector, meet
  in a null set.
* `slab_fillsSpace`: if isometric copies `g k '' P` lie in the four slabs, meet each other in null sets, and have
  total volume at least the covolume, then `P` fills space (by `tiling_of_cells`).
* `tp_par_eq`, `volume_tp_par_ge`: a triangular prism with parallel ends is an affine image of the standard prism,
  so its volume is at least `|T det(O₁ - O₀, O₂ - O₀, d)| / 2`.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

theorem int_abs_ge_one {x : ℤ} (h : x ≠ 0) : (1 : ℝ) ≤ |(x : ℝ)| := by
  have : (1 : ℤ) ≤ |x| := Int.one_le_abs h
  exact_mod_cast this

/-- **the integer lemma** for the hexagonal lattice -/
theorem hex_int (a u β : ℝ) (ha : 0 ≤ a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x₀ x₁ : ℤ) (h : ¬ (x₀ = 0 ∧ x₁ = 0)) :
    1 ≤ |a * x₀ + x₁| ∨ 1 ≤ |u * x₀ + (u - 1) * x₁| ∨ 1 ≤ |(x₀ : ℝ) + β * x₁| := by
  by_cases h0 : x₀ = 0
  · have h1 : x₁ ≠ 0 := fun h1 => h ⟨h0, h1⟩
    left; simp only [h0, Int.cast_zero, mul_zero, zero_add]; exact int_abs_ge_one h1
  by_cases h1 : x₁ = 0
  · right; right; simp only [h1, Int.cast_zero, mul_zero, add_zero]; exact int_abs_ge_one h0
  rcases lt_or_gt_of_ne h0 with hx0 | hx0 <;> rcases lt_or_gt_of_ne h1 with hx1 | hx1
  · -- both negative
    have e0 : (x₀ : ℝ) ≤ -1 := by exact_mod_cast (show x₀ ≤ -1 by omega)
    have e1 : (x₁ : ℝ) ≤ -1 := by exact_mod_cast (show x₁ ≤ -1 by omega)
    left; rw [abs_of_neg (by nlinarith)]; nlinarith
  · -- x₀ < 0 < x₁
    have e0 : (x₀ : ℝ) ≤ -1 := by exact_mod_cast (show x₀ ≤ -1 by omega)
    have e1 : (1 : ℝ) ≤ x₁ := by exact_mod_cast (show 1 ≤ x₁ by omega)
    right; left; rw [abs_of_neg (by nlinarith)]; nlinarith
  · -- x₁ < 0 < x₀
    have e0 : (1 : ℝ) ≤ x₀ := by exact_mod_cast (show 1 ≤ x₀ by omega)
    have e1 : (x₁ : ℝ) ≤ -1 := by exact_mod_cast (show x₁ ≤ -1 by omega)
    right; left; rw [abs_of_pos (by nlinarith)]; nlinarith
  · -- both positive
    have e0 : (1 : ℝ) ≤ x₀ := by exact_mod_cast (show 1 ≤ x₀ by omega)
    have e1 : (1 : ℝ) ≤ x₁ := by exact_mod_cast (show 1 ≤ x₁ by omega)
    left; rw [abs_of_pos (by nlinarith)]; nlinarith

/-- the slab of width 1 around `⟪N, z⟫ = c` -/
def slab (N : Space) (c : ℝ) : Set Space := {z | |inner ℝ N z - c| ≤ 1 / 2}

theorem mem_slab {N z : Space} {c : ℝ} : z ∈ slab N c ↔ |inner ℝ N z - c| ≤ 1 / 2 := by
  simp [slab]

/-- **sets in one slab, the second translated by a vector that moves the slab by at least 1, meet in a null
set** -/
theorem gap_null {N : Space} (hN : N ≠ 0) {c : ℝ} {K K' : Set Space} (hK : K ⊆ slab N c) (hK' : K' ⊆ slab N c)
    {v : Space} (hv : 1 ≤ |inner ℝ N v|) : volume (K ∩ (v +ᵥ K')) = 0 := by
  rcases le_or_gt 0 (inner ℝ N v) with h | h
  · rw [abs_of_nonneg h] at hv
    apply null_of_sides hN (c := c + 1 / 2)
    · intro z hz; have := abs_le.mp (mem_slab.mp (hK hz)); linarith [this.2]
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
      have := abs_le.mp (mem_slab.mp (hK' hw))
      rw [vadd_eq_add, inner_add_right]; linarith [this.1]
  · rw [abs_of_neg h] at hv
    rw [inter_comm]
    apply null_of_sides hN (c := c - 1 / 2)
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
      have := abs_le.mp (mem_slab.mp (hK' hw))
      rw [vadd_eq_add, inner_add_right]; linarith [this.2]
    · intro z hz; have := abs_le.mp (mem_slab.mp (hK hz)); linarith [this.1]

theorem inner_latR (N : Space) (b : Fin 3 → Space) (x : Fin 3 → ℤ) :
    inner ℝ N (latR b x) = x 0 * inner ℝ N (b 0) + x 1 * inner ℝ N (b 1) + x 2 * inner ℝ N (b 2) := by
  simp [latR, Fin.sum_univ_three, inner_add_right, inner_smul_right]

/-- the data of a prism over a centrally symmetric hexagon in slab coordinates -/
structure HexData where
  b : Fin 3 → Space
  N : Fin 4 → Space
  c : Fin 4 → ℝ
  a : ℝ
  u : ℝ
  β : ℝ
  ha : 0 ≤ a
  hu0 : 0 ≤ u
  hu1 : u ≤ 1
  v0 : inner ℝ (N 0) (b 0) = a ∧ inner ℝ (N 0) (b 1) = 1 ∧ inner ℝ (N 0) (b 2) = 0
  v1 : inner ℝ (N 1) (b 0) = u ∧ inner ℝ (N 1) (b 1) = u - 1 ∧ inner ℝ (N 1) (b 2) = 0
  v2 : inner ℝ (N 2) (b 0) = 1 ∧ inner ℝ (N 2) (b 1) = β ∧ inner ℝ (N 2) (b 2) = 0
  v3 : inner ℝ (N 3) (b 0) = 0 ∧ inner ℝ (N 3) (b 1) = 0 ∧ inner ℝ (N 3) (b 2) = 1

namespace HexData

variable (H : HexData)

/-- the hexagonal prism: the intersection of the four slabs -/
def box : Set Space := ⋂ i, slab (H.N i) (H.c i)

theorem N_ne (i : Fin 4) : H.N i ≠ 0 := by
  intro h0
  fin_cases i
  · have := H.v0.2.1; simp only [Fin.zero_eta] at h0; rw [h0, inner_zero_left] at this; exact zero_ne_one this
  · have := H.v1; simp only [Fin.mk_one] at h0; rw [h0, inner_zero_left, inner_zero_left] at this
    linarith [this.1, this.2.1]
  · have := H.v2.1; simp only [Fin.reduceFinMk] at h0; rw [h0, inner_zero_left] at this; exact zero_ne_one this
  · have := H.v3.2.2; simp only [Fin.reduceFinMk] at h0; rw [h0, inner_zero_left] at this; exact zero_ne_one this

/-- **two sets in the hexagonal prism, the second translated by a non-zero lattice vector, meet in a null set** -/
theorem lattice_null {K K' : Set Space} (hK : K ⊆ H.box) (hK' : K' ⊆ H.box) {x : Fin 3 → ℤ} (hx : x ≠ 0) :
    volume (K ∩ (latR H.b x +ᵥ K')) = 0 := by
  have hs : ∀ i, K ⊆ slab (H.N i) (H.c i) := fun i => hK.trans (iInter_subset _ i)
  have hs' : ∀ i, K' ⊆ slab (H.N i) (H.c i) := fun i => hK'.trans (iInter_subset _ i)
  have val : ∀ i, inner ℝ (H.N i) (latR H.b x) =
      x 0 * inner ℝ (H.N i) (H.b 0) + x 1 * inner ℝ (H.N i) (H.b 1) + x 2 * inner ℝ (H.N i) (H.b 2) :=
    fun i => inner_latR _ _ _
  by_cases h2 : x 2 = 0
  · have h01 : ¬ (x 0 = 0 ∧ x 1 = 0) := by
      rintro ⟨h0, h1⟩
      apply hx; funext r; fin_cases r <;> simp [h0, h1, h2]
    rcases hex_int H.a H.u H.β H.ha H.hu0 H.hu1 (x 0) (x 1) h01 with h | h | h
    · apply gap_null (H.N_ne 0) (hs 0) (hs' 0)
      rw [val, H.v0.1, H.v0.2.1, H.v0.2.2, h2]; simpa [mul_comm] using h
    · apply gap_null (H.N_ne 1) (hs 1) (hs' 1)
      rw [val, H.v1.1, H.v1.2.1, H.v1.2.2, h2]; simpa [mul_comm] using h
    · apply gap_null (H.N_ne 2) (hs 2) (hs' 2)
      rw [val, H.v2.1, H.v2.2.1, H.v2.2.2, h2]; simpa [mul_comm] using h
  · apply gap_null (H.N_ne 3) (hs 3) (hs' 3)
    rw [val, H.v3.1, H.v3.2.1, H.v3.2.2]
    simpa using int_abs_ge_one h2

/-- **a piece whose copies fill the hexagonal prism fills space** -/
theorem fillsSpace {m : ℕ} (hb : rdet (H.b 0) (H.b 1) (H.b 2) ≠ 0) {P : Set Space} (hPc : IsCompact P)
    (hPv : Convex ℝ P) (g : Fin m → Space ≃ᵃⁱ[ℝ] Space) (hbox : ∀ k, g k '' P ⊆ H.box)
    (hnull : ∀ k k', k ≠ k' → volume (g k '' P ∩ g k' '' P) = 0)
    (hvol : ENNReal.ofReal |rdet (H.b 0) (H.b 1) (H.b 2)| ≤ ∑ k, volume (g k '' P)) : FillsSpace P := by
  refine ⟨_, _, tiling_of_cells hb hPc hPv g ?_ hvol⟩
  intro k k' x hne
  by_cases hx : x = 0
  · subst hx
    rw [latR_zero, zero_vadd]
    exact hnull k k' (fun h => hne ⟨h, rfl⟩)
  · exact H.lattice_null (hbox k) (hbox k') hx

end HexData

/-! ## Volumes of triangular prisms with parallel ends -/

/-- a triangular prism with parallel ends is the image of the standard prism under an affine map -/
theorem tp_par_eq (O : Fin 3 → Space) (d : Space) (u : Fin 3 → ℝ) (T : ℝ) :
    tp O d u (fun i => u i + T) = (O 0 + u 0 • d) +ᵥ (prismL O d u T '' prismCert.piece) := by
  rw [Cert.piece, hullL, LinearMap.image_convexHull, ← convexHull_vadd, tp]
  congr 1
  ext z
  simp only [mem_union, mem_range, Set.mem_vadd_set, mem_image, cornerSet, mem_ofPred_eq, vadd_eq_add]
  have hc : ∀ x : Q3, prismL O d u T (toSp x) = (x 0 : ℝ) • (O 1 - O 0 + (u 1 - u 0) • d) +
      (x 1 : ℝ) • (O 2 - O 0 + (u 2 - u 0) • d) + (x 2 : ℝ) • (T • d) := fun x => rfl
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact ⟨_, ⟨toSp ![0, 0, 0], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp⟩
      · exact ⟨_, ⟨toSp ![1, 0, 0], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
      · exact ⟨_, ⟨toSp ![0, 1, 0], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
    · fin_cases i
      · exact ⟨_, ⟨toSp ![0, 0, 1], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
      · exact ⟨_, ⟨toSp ![1, 0, 1], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
      · exact ⟨_, ⟨toSp ![0, 1, 1], ⟨_, by simp [prismCert, prismCorners], rfl⟩, rfl⟩, by rw [hc]; simp; module⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    simp only [prismCert, prismCorners, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hc]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp; module⟩
    · exact Or.inl ⟨2, by simp; module⟩
    · exact Or.inr ⟨0, by simp; module⟩
    · exact Or.inr ⟨1, by simp; module⟩
    · exact Or.inr ⟨2, by simp; module⟩

/-- the standard prism has volume at least `1/2` (its three tetrahedra) -/
theorem volume_prism_ge : ENNReal.ofReal (1 / 2) ≤ volume prismCert.piece := by
  have h1 := Cert.volume_cell_ge prismCert_check ⟨0, by decide⟩
  have e1 : prismCert.cell ⟨0, by decide⟩ = prismCert.piece := by
    rw [Cert.cell, Cert.piece]
    congr 1
    decide +kernel
  have e2 : ((List.finRange prismCert.tets.length).map fun p => prismCert.tetVol ⟨0, by decide⟩ p).sum = 1 / 2 := by
    decide +kernel
  rw [e1, e2] at h1
  simpa using h1

/-- **the volume of a triangular prism with parallel ends** is at least `|T det(O₁ - O₀, O₂ - O₀, d)| / 2` -/
theorem volume_tp_par_ge (O : Fin 3 → Space) (d : Space) (u : Fin 3 → ℝ) (T : ℝ) :
    ENNReal.ofReal (|T * rdet (O 1 - O 0) (O 2 - O 0) d| / 2) ≤ volume (tp O d u (fun i => u i + T)) := by
  rw [tp_par_eq, measure_vadd, Measure.addHaar_image_linearMap, det_prismL, div_eq_mul_one_div,
    ENNReal.ofReal_mul (abs_nonneg _)]
  gcongr
  exact volume_prism_ge

end GoldbergRevisited
