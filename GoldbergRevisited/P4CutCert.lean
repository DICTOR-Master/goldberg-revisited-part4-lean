module

public import GoldbergRevisited.P4CutHull
public import GoldbergRevisited.P4FaceData

@[expose] public section

/-!
# Certificates for a convex hull of listed corners cut by a plane

`hull_cut_le`, `hull_cut_ge`: the hull of the corners `V` cut by a half-space is the hull of the corners `U`, given: which
corners of `V` are kept; each `U k` in the hull of `V` and in the half-space; each kept corner in the hull of `U`; and, for
each kept corner and each corner cut away, the point where their segment crosses the plane in the hull of `U`
(`convexHull_inter_halfSpace`). `mem_hull_two`, `cross_mem` give these memberships from explicit weights.
-/

namespace GoldbergRevisited

open Set

/-- the linear form `z ↦ n · z` -/
def lin3 (n : Space) : Space →ₗ[ℝ] ℝ where
  toFun z := n 0 * z 0 + n 1 * z 1 + n 2 * z 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem lin3_apply (n z : Space) : lin3 n z = n 0 * z 0 + n 1 * z 1 + n 2 * z 2 := rfl

theorem lin3_neg (n z : Space) : lin3 (-n) z = -(n 0 * z 0 + n 1 * z 1 + n 2 * z 2) := by
  rw [lin3_apply]; simp; ring

theorem mem_hull_two {n : ℕ} (V : Fin n → Space) (i j : Fin n) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {x : Space}
    (hx : x = (1 - t) • V i + t • V j) : x ∈ convexHull ℝ (Set.range V) := by
  rw [hx]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_range_self i)) (subset_convexHull ℝ _ (Set.mem_range_self j)) (by linarith) h0 (by ring)

theorem mem_hull_three {m : ℕ} (U : Fin m → Space) (k1 k2 k3 : Fin m) (w1 w2 w3 : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (h3 : 0 ≤ w3) (hs : w1 + w2 + w3 = 1) {x : Space} (hx : x = w1 • U k1 + w2 • U k2 + w3 • U k3) :
    x ∈ convexHull ℝ (Set.range U) := by
  have hT := convex_convexHull ℝ (Set.range U)
  have a1 : U k1 ∈ convexHull ℝ (Set.range U) := subset_convexHull ℝ _ ⟨k1, rfl⟩
  have a2 : U k2 ∈ convexHull ℝ (Set.range U) := subset_convexHull ℝ _ ⟨k2, rfl⟩
  have a3 : U k3 ∈ convexHull ℝ (Set.range U) := subset_convexHull ℝ _ ⟨k3, rfl⟩
  rcases (add_nonneg h1 h2).eq_or_lt with h | h
  · have e1 : w1 = 0 := by linarith
    have e2 : w2 = 0 := by linarith
    have e3 : w3 = 1 := by linarith
    rw [hx, e1, e2, e3]; simpa using a3
  · have h12 := hT a1 a2 (div_nonneg h1 h.le) (div_nonneg h2 h.le) (by field_simp)
    have := hT h12 a3 h.le h3 hs
    rw [hx]
    convert this using 1
    rw [smul_add, smul_smul, smul_smul]
    congr 2 <;> field_simp

theorem cross_mem {n m : ℕ} (V : Fin n → Space) (U : Fin m → Space) (nr : Space) (d : ℝ) (i j : Fin n) (k1 k2 k3 : Fin m)
    (w1 w2 w3 t : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (hs : w1 + w2 + w3 = 1)
    (hne : lin3 nr (V j) - lin3 nr (V i) ≠ 0) (ht : t * (lin3 nr (V j) - lin3 nr (V i)) = d - lin3 nr (V i))
    (hx : (1 - t) • V i + t • V j = w1 • U k1 + w2 • U k2 + w3 • U k3) :
    cutPt (lin3 nr) d (V i) (V j) ∈ convexHull ℝ (Set.range U) := by
  refine mem_hull_three U k1 k2 k3 w1 w2 w3 h1 h2 h3 hs ?_
  rw [← hx, cutPt]
  have e : t = (d - lin3 nr (V i)) / (lin3 nr (V j) - lin3 nr (V i)) := by rw [eq_div_iff hne]; exact ht
  rw [e]
  congr 2
  field_simp
  ring

theorem hull_cut {n m : ℕ} (V : Fin n → Space) (U : Fin m → Space) (nr : Space) (d : ℝ) (below : Fin n → Bool)
    (hb : ∀ i, below i = true → lin3 nr (V i) ≤ d) (ha : ∀ i, below i = false → d < lin3 nr (V i))
    (hU : ∀ k, U k ∈ convexHull ℝ (Set.range V) ∧ lin3 nr (U k) ≤ d)
    (hkeep : ∀ i, below i = true → V i ∈ convexHull ℝ (Set.range U))
    (hcross : ∀ i j, below i = true → below j = false → cutPt (lin3 nr) d (V i) (V j) ∈ convexHull ℝ (Set.range U)) :
    convexHull ℝ (Set.range V) ∩ {z | lin3 nr z ≤ d} = convexHull ℝ (Set.range U) := by
  classical
  have hs : ((Finset.univ.image V : Finset Space) : Set Space) = Set.range V := by simp
  have key := convexHull_inter_halfSpace (Finset.univ.image V) (lin3 nr) d
  rw [hs] at key
  apply Set.Subset.antisymm
  · rw [key]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro x (⟨hx, hfx⟩ | ⟨b, hb', a, ha', hfb, hfa, rfl⟩)
    · obtain ⟨i, rfl⟩ : ∃ i, V i = x := by simpa using hx
      cases hbi : below i with
      | true => exact hkeep i hbi
      | false => exact absurd hfx (not_le.2 (ha i hbi))
    · obtain ⟨i, rfl⟩ : ∃ i, V i = b := by simpa using hb'
      obtain ⟨j, rfl⟩ : ∃ j, V j = a := by simpa using ha'
      have hi : below i = true := by
        cases h : below i with
        | true => rfl
        | false => exact absurd hfb (not_le.2 (ha i h))
      have hj : below j = false := by
        cases h : below j with
        | false => rfl
        | true => exact absurd (hb j h) (not_le.2 hfa)
      exact hcross i j hi hj
  · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_halfSpace_le (lin3 nr).isLinear d))
    rintro _ ⟨k, rfl⟩
    exact hU k

/-- the cut by `n · z ≤ d` -/
theorem hull_cut_le {n m : ℕ} (V : Fin n → Space) (U : Fin m → Space) (nr : Space) (d : ℝ)
    (h : convexHull ℝ (Set.range V) ∩ {z | lin3 nr z ≤ d} = convexHull ℝ (Set.range U)) :
    convexHull ℝ (Set.range V) ∩ {z | inner ℝ nr z ≤ d} = convexHull ℝ (Set.range U) := by
  rw [← h]; congr 1; ext z; simp only [Set.mem_ofPred_eq, inner3]; rfl

/-- the cut by `0 ≤ n · z` -/
theorem hull_cut_ge {n m : ℕ} (V : Fin n → Space) (U : Fin m → Space) (nr : Space)
    (h : convexHull ℝ (Set.range V) ∩ {z | lin3 (-nr) z ≤ 0} = convexHull ℝ (Set.range U)) :
    convexHull ℝ (Set.range V) ∩ {z | 0 ≤ inner ℝ nr z} = convexHull ℝ (Set.range U) := by
  rw [← h]; congr 1; ext z; simp only [Set.mem_ofPred_eq, inner3, lin3_neg]
  constructor <;> intro h <;> linarith

end GoldbergRevisited
