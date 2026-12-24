module

public import GoldbergRevisited.P4HexChart

@[expose] public section

/-!
# Goldberg's 8-II (the right prisms over the hexagons of the second family): every member fills space

A hexagon `A B C D E F` of the second family has `B + C + E = 2π`, `AB = DE` and `CD = EF` (Reinhardt's type 2). Its
plane tiling has the group pgg, and three tiles meet at every corner.

**Normal form.** The glide reflection `g (x, y) = (x + p, -y)` takes the side `AB` to `DE`; the half-turn about
`(0, q/2)` exchanges `A` and `F`, the half-turn about `(0, -q/2)` exchanges `B` and `C`; then the glide reflection
`(x, y) ↦ (p - x, y + q)` takes `CD` to `EF`. So `A = (a₁, a₂)`, `B = (b₁, b₂)`, `C = (-b₁, -q - b₂)`,
`D = (a₁ + p, -a₂)`, `E = (b₁ + p, -b₂)`, `F = (-a₁, q - a₂)`: six parameters, the four of the type and the scale and
position along the glide axis. The motions of a cell are `id`, `g`, the half-turn and their product; the lattice is
`(2p, 0), (0, 2q)`, the cell holds four hexagons and the hexagon's area is `p q`.

**Proof.** By `tiling_of_local_cover`: the copies cover a ball round each of their points (`hex_open`, from the star
of the base tile, `h2_star`: the tile across each side and the third edge at each corner), and their volumes add up
to the covolume (`prism6_volume_le`). The only hypothesis is that the hexagon is strictly convex. The file is written
by `scripts/gen_hexfam.py`, which checks each identity at random rational parameters before writing it; Lean checks
it for all parameters. With Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

section H2

def h2e1 : Fin 4 → ℝ := ![1, 1, -1, -1]
def h2e2 : Fin 4 → ℝ := ![1, -1, -1, 1]
def h2c1 (p : ℝ) : Fin 4 → ℝ := ![0, p, 0, p]
def h2c2 (q : ℝ) : Fin 4 → ℝ := ![0, 0, q, -q]

/-- the plane motions: `id`, the glide reflection, the half-turn and their product (`k = 0 … 3`), followed by the
lattice translation `(2 p x₀, 2 q x₁)` -/
def h2map (p q : ℝ) (k : Fin 4) (x0 x1 : ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (h2e1 k * v.1 + h2c1 p k + 2 * p * x0, h2e2 k * v.2 + h2c2 q k + 2 * q * x1)

/-- the four motions of space over them (the height kept) -/
noncomputable def h2cell (p q : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![isoR ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, 0, 0],
    isoR ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p, 0, 0],
    isoR ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[0, q, 0],
    isoR ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp) !₂[p, -q, 0]]

/-- the lattice -/
noncomputable def h2b (p q H : ℝ) : Fin 3 → Space := ![!₂[2 * p, 0, 0], !₂[0, 2 * q, 0], !₂[0, 0, H]]

/-- the union of all copies -/
def h2U (a1 a2 b1 b2 p q H : ℝ) : Set Space :=
  ⋃ k, ⋃ x : Fin 3 → ℤ, latR (h2b p q H) x +ᵥ h2cell p q k '' convexHull ℝ (liftP 0 '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)))

/-- a plane copy of the hexagon -/
def h2PC (a1 a2 b1 b2 p q : ℝ) (k : Fin 4) (x0 x1 : ℤ) : Set (ℝ × ℝ) :=
  h2map p q k x0 x1 '' convexHull ℝ ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ))

variable {a1 a2 b1 b2 p q H : ℝ}

theorem h2cell_apply (k : Fin 4) (v : Space) :
    h2cell p q k v = !₂[h2e1 k * v 0 + h2c1 p k, h2e2 k * v 1 + h2c2 q k, v 2] := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [h2cell, isoR_coord, h2e1, h2e2, h2c1, h2c2] <;> ring

theorem h2lat (x : Fin 3 → ℤ) : latR (h2b p q H) x = !₂[2 * p * (x 0 : ℝ), 2 * q * x 1, H * x 2] := by
  ext i; fin_cases i <;> simp [latR, h2b, Fin.sum_univ_three] <;> ring

theorem convex_h2PC (k : Fin 4) (x0 x1 : ℤ) : Convex ℝ (h2PC a1 a2 b1 b2 p q k x0 x1) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v, convex_convexHull ℝ _ hu hv ha hb hab, ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  ext <;> simp [h2map] <;> ring

theorem h2mem {k : Fin 4} {x0 x1 : ℤ} {u V : ℝ × ℝ} (hV : V ∈ ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)))
    (h : u = h2map p q k x0 x1 V) : u ∈ h2PC a1 a2 b1 b2 p q k x0 x1 :=
  h ▸ mem_image_of_mem _ (subset_convexHull ℝ _ hV)

/-- **columns**: every point over a plane copy lies in the union (the height reduced by the vertical lattice) -/
theorem h2_col (hH : 0 < H) (k : Fin 4) (x0 x1 : ℤ) (w : Space) (hw : (w 0, w 1) ∈ h2PC a1 a2 b1 b2 p q k x0 x1) :
    w ∈ h2U a1 a2 b1 b2 p q H := by
  obtain ⟨r, hr, he⟩ := hw
  have e0 := congrArg Prod.fst he
  have e1 := congrArg Prod.snd he
  simp only [h2map] at e0 e1
  set m := ⌊w 2 / H⌋ with hm
  have hm1 : (m : ℝ) * H ≤ w 2 := by
    have := Int.floor_le (w 2 / H); rwa [le_div_iff₀ hH] at this
  have hm2 : w 2 < ((m : ℝ) + 1) * H := by
    have := Int.lt_floor_add_one (w 2 / H); rwa [div_lt_iff₀ hH] at this
  have hv : !₂[r.1, r.2, w 2 - m * H] ∈ convexHull ℝ (liftP 0 '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ))) :=
    prism_mem hH hr (by linarith) (by nlinarith)
  refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨![x0, x1, m], ?_⟩⟩
  refine Set.mem_vadd_set.2 ⟨_, mem_image_of_mem _ hv, ?_⟩
  rw [h2cell_apply, h2lat]
  ext i; fin_cases i
  · simp [vadd_eq_add]; linarith
  · simp [vadd_eq_add]; linarith
  · simp [vadd_eq_add]; ring

theorem h2PC_sub_W (hH : 0 < H) (k : Fin 4) (x0 x1 : ℤ) : h2PC a1 a2 b1 b2 p q k x0 x1 ⊆ colW (h2U a1 a2 b1 b2 p q H) :=
  fun _ hu w hw => h2_col hH k x0 x1 w (hw ▸ hu)

theorem h2U_mem {k : Fin 4} (x : Fin 3 → ℤ) {v0 w : Space} (hv0 : v0 ∈ convexHull ℝ (liftP 0 '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ))))
    (hw : w = latR (h2b p q H) x +ᵥ h2cell p q k v0) : w ∈ h2U a1 a2 b1 b2 p q H :=
  mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨x, Set.mem_vadd_set.2 ⟨_, mem_image_of_mem _ hv0, hw.symm⟩⟩⟩

/-- the motions keep the union -/
theorem h2U_inv (k : Fin 4) (x : Fin 3 → ℤ) {v : Space} (hv : v ∈ h2U a1 a2 b1 b2 p q H) :
    latR (h2b p q H) x +ᵥ h2cell p q k v ∈ h2U a1 a2 b1 b2 p q H := by
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hv
  obtain ⟨x', hx'⟩ := mem_iUnion.1 hk'
  obtain ⟨_, ⟨v0, hv0, rfl⟩, rfl⟩ := Set.mem_vadd_set.1 hx'
  fin_cases k <;> fin_cases k'
  · exact h2U_mem (k := 0) ![x 0 + x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 1) ![x 0 + x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 2) ![x 0 + x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 3) ![x 0 + x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 1) ![x 0 + x' 0, x 1 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 0) ![x 0 + x' 0 + 1, x 1 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 3) ![x 0 + x' 0, x 1 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 2) ![x 0 + x' 0 + 1, x 1 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 2) ![x 0 - x' 0, x 1 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 3) ![x 0 - x' 0 - 1, x 1 - x' 1 + 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 0) ![x 0 - x' 0, x 1 - x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 1) ![x 0 - x' 0 - 1, x 1 - x' 1 + 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 3) ![x 0 - x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 2) ![x 0 - x' 0, x 1 + x' 1 - 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 1) ![x 0 - x' 0, x 1 + x' 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)
  · exact h2U_mem (k := 0) ![x 0 - x' 0, x 1 + x' 1 - 1, x 2 + x' 2] hv0 (by
      simp only [h2cell_apply, h2lat]; ext i; fin_cases i <;> simp [vadd_eq_add, h2e1, h2e2, h2c1, h2c2] <;> ring)

/-! ## The six tiles round the base tile -/

/-- point identities: coordinates -/
macro "h2eq" : tactic => `(tactic| (ext <;> simp [h2map, h2e1, h2e2, h2c1, h2c2, Octahedra.hex2Pts] <;> ring))

/-- cone identities: coordinates -/
macro "h2cr" : tactic => `(tactic| (simp [cr2, Octahedra.hex2Pts] <;> ring))

theorem h2_fan : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 1) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) + cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) +
    cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) + cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) = 2 * (p * q) := by
  h2cr

set_option maxHeartbeats 2000000 in
/-- **the star of the base tile**: the tile across each side, and the third edge at each corner -/
theorem h2_star (hH : 0 < H) (hc : CP6 (Octahedra.hex2Pts a1 a2 b1 b2 p q 0) (Octahedra.hex2Pts a1 a2 b1 b2 p q 1) (Octahedra.hex2Pts a1 a2 b1 b2 p q 2) (Octahedra.hex2Pts a1 a2 b1 b2 p q 3) (Octahedra.hex2Pts a1 a2 b1 b2 p q 4) (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) :
    HexStar (colW (h2U a1 a2 b1 b2 p q H)) (convexHull ℝ ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ))) (Octahedra.hex2Pts a1 a2 b1 b2 p q 0) (Octahedra.hex2Pts a1 a2 b1 b2 p q 1) (Octahedra.hex2Pts a1 a2 b1 b2 p q 2) (Octahedra.hex2Pts a1 a2 b1 b2 p q 3) (Octahedra.hex2Pts a1 a2 b1 b2 p q 4) (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)
      (h2PC a1 a2 b1 b2 p q 1 (-1) (0)) (h2PC a1 a2 b1 b2 p q 2 (0) (-1)) (h2PC a1 a2 b1 b2 p q 3 (0) (0)) (h2PC a1 a2 b1 b2 p q 1 (0) (0)) (h2PC a1 a2 b1 b2 p q 3 (0) (1)) (h2PC a1 a2 b1 b2 p q 2 (0) (0))
      ((-b1 - p, q + b2) : ℝ × ℝ) ((-a1 - p, a2 - q) : ℝ × ℝ) ((-a1, -q - a2) : ℝ × ℝ) ((p - a1, a2 - q) : ℝ × ℝ) ((p - b1, q + b2) : ℝ × ℝ) ((-b1, q - b2) : ℝ × ℝ) := by
  have hc' := hc
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24⟩ := hc'
  refine ⟨hc, fun y hy => h2PC_sub_W hH 0 0 0 ⟨y, hy, by ext <;> simp [h2map, h2e1, h2e2, h2c1, h2c2]⟩, convex_convexHull ℝ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact ⟨h2PC_sub_W hH 1 (-1) (0), convex_h2PC 1 (-1) (0),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) (by simp) (by h2eq),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) (by simp) (by h2eq)⟩
  · exact ⟨h2PC_sub_W hH 2 (0) (-1), convex_h2PC 2 (0) (-1),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) (by simp) (by h2eq),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) (by simp) (by h2eq)⟩
  · exact ⟨h2PC_sub_W hH 3 (0) (0), convex_h2PC 3 (0) (0),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) (by simp) (by h2eq),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) (by simp) (by h2eq)⟩
  · exact ⟨h2PC_sub_W hH 1 (0) (0), convex_h2PC 1 (0) (0),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) (by simp) (by h2eq),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) (by simp) (by h2eq)⟩
  · exact ⟨h2PC_sub_W hH 3 (0) (1), convex_h2PC 3 (0) (1),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) (by simp) (by h2eq),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) (by simp) (by h2eq)⟩
  · exact ⟨h2PC_sub_W hH 2 (0) (0), convex_h2PC 2 (0) (0),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) (by simp) (by h2eq),
      h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) (by simp) (by h2eq), h2mem (V := (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) (by simp) (by h2eq)⟩
  · have e : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) (((-b1 - p, q + b2) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) := by h2cr
    rw [e]; exact t24
  · have e : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) (((-a1 - p, a2 - q) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) := by h2cr
    rw [e]; exact t20
  · have e : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 1) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) (((-a1, -q - a2) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) := by h2cr
    rw [e]; exact t8
  · have e : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) (((p - a1, a2 - q) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) := by h2cr
    rw [e]; exact t24
  · have e : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) (((p - b1, q + b2) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) := by h2cr
    rw [e]; exact t8
  · have e : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) (((-b1, q - b2) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) := by h2cr
    rw [e]; exact t16
  · have e : cr2 (((-b1 - p, q + b2) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 1) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) := by h2cr
    rw [e]; exact t16
  · have e : cr2 (((-a1 - p, a2 - q) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 1)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 1) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) := by h2cr
    rw [e]; exact t12
  · have e : cr2 (((-a1, -q - a2) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) := by h2cr
    rw [e]; exact t20
  · have e : cr2 (((p - a1, a2 - q) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 1) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) := by h2cr
    rw [e]; exact t4
  · have e : cr2 (((p - b1, q + b2) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 1) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) := by h2cr
    rw [e]; exact t12
  · have e : cr2 (((-b1, q - b2) : ℝ × ℝ) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 1) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) := by h2cr
    rw [e]; exact t4

/-! ## The tiling -/

theorem h2_open (hH : 0 < H) (hc : CP6 (Octahedra.hex2Pts a1 a2 b1 b2 p q 0) (Octahedra.hex2Pts a1 a2 b1 b2 p q 1) (Octahedra.hex2Pts a1 a2 b1 b2 p q 2) (Octahedra.hex2Pts a1 a2 b1 b2 p q 3) (Octahedra.hex2Pts a1 a2 b1 b2 p q 4) (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) :
    ∀ z ∈ h2U a1 a2 b1 b2 p q H, ∃ ε > 0, Metric.ball z ε ⊆ h2U a1 a2 b1 b2 p q H :=
  hex_open hH (fun k => ⇑(h2cell p q k)) (h2b p q H)
    (fun k => ⟨(h2cell p q k).symm, (h2cell p q k).symm.continuous, (h2cell p q k).apply_symm_apply,
      (h2cell p q k).symm_apply_apply⟩)
    (h2_star hH hc) (fun k x _ hv => h2U_inv k x hv)

theorem h2_fan_pos (hc : CP6 (Octahedra.hex2Pts a1 a2 b1 b2 p q 0) (Octahedra.hex2Pts a1 a2 b1 b2 p q 1) (Octahedra.hex2Pts a1 a2 b1 b2 p q 2) (Octahedra.hex2Pts a1 a2 b1 b2 p q 3) (Octahedra.hex2Pts a1 a2 b1 b2 p q 4) (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) : (0 : ℝ) < 2 * (p * q) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24⟩ := hc
  have e2 : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 2) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 2)) := by h2cr
  have e3 : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 3) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 3)) := by h2cr
  have e4 : cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 4) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 0)) = cr2 ((Octahedra.hex2Pts a1 a2 b1 b2 p q 5) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) ((Octahedra.hex2Pts a1 a2 b1 b2 p q 0) - (Octahedra.hex2Pts a1 a2 b1 b2 p q 4)) := by h2cr
  have := @h2_fan a1 a2 b1 b2 p q
  linarith

theorem h2_rdet : rdet (h2b p q H 0) (h2b p q H 1) (h2b p q H 2) = 4 * (p * q) * H := by
  simp [rdet, h2b]; ring

theorem h2_vol (hH : 0 < H) (hc : CP6 (Octahedra.hex2Pts a1 a2 b1 b2 p q 0) (Octahedra.hex2Pts a1 a2 b1 b2 p q 1) (Octahedra.hex2Pts a1 a2 b1 b2 p q 2) (Octahedra.hex2Pts a1 a2 b1 b2 p q 3) (Octahedra.hex2Pts a1 a2 b1 b2 p q 4) (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) :
    ∑ k, volume (h2cell p q k '' convexHull ℝ (liftP 0 '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)))) ≤
      ENNReal.ofReal |rdet (h2b p q H 0) (h2b p q H 1) (h2b p q H 2)| := by
  have hpq : (0 : ℝ) < p * q := by linarith [h2_fan_pos hc]
  have hv := prism6_volume_le hc hH
  rw [h2_fan] at hv
  simp only [Fin.sum_univ_four, volume_isometry_image]
  rw [h2_rdet, abs_of_pos (mul_pos (mul_pos (by norm_num) hpq) hH)]
  calc _ ≤ ENNReal.ofReal (2 * (p * q) * H / 2) + ENNReal.ofReal (2 * (p * q) * H / 2) +
        ENNReal.ofReal (2 * (p * q) * H / 2) + ENNReal.ofReal (2 * (p * q) * H / 2) := by gcongr
    _ = ENNReal.ofReal (4 * (p * q) * H) := by
        have h0 : (0 : ℝ) ≤ 2 * (p * q) * H / 2 := by positivity
        rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) h0,
          ← ENNReal.ofReal_add (by positivity) h0]
        congr 1; ring

/-- **the right prism of height `H` over every strictly convex hexagon of the second family fills space** -/
theorem h2_fillsSpace (hH : 0 < H) (hc : CP6 (Octahedra.hex2Pts a1 a2 b1 b2 p q 0) (Octahedra.hex2Pts a1 a2 b1 b2 p q 1) (Octahedra.hex2Pts a1 a2 b1 b2 p q 2) (Octahedra.hex2Pts a1 a2 b1 b2 p q 3) (Octahedra.hex2Pts a1 a2 b1 b2 p q 4) (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)) : FillsSpace (convexHull ℝ (liftP 0 '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)))) := by
  have hpq : (0 : ℝ) < p * q := by linarith [h2_fan_pos hc]
  have hb : rdet (h2b p q H 0) (h2b p q H 1) (h2b p q H 2) ≠ 0 := by
    rw [h2_rdet]; exact (mul_pos (mul_pos (by norm_num) hpq) hH).ne'
  have hS : ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)).Finite := by simp
  have hfin : (liftP 0 '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)) ∪ liftP H '' ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ))).Finite := (hS.image _).union (hS.image _)
  exact ⟨_, _, tiling_of_local_cover (b := h2b p q H) hb (hfin.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    ⟨_, subset_convexHull ℝ _ (Or.inl (mem_image_of_mem _ (by simp : (Octahedra.hex2Pts a1 a2 b1 b2 p q 0) ∈ ({(Octahedra.hex2Pts a1 a2 b1 b2 p q 0), (Octahedra.hex2Pts a1 a2 b1 b2 p q 1), (Octahedra.hex2Pts a1 a2 b1 b2 p q 2), (Octahedra.hex2Pts a1 a2 b1 b2 p q 3), (Octahedra.hex2Pts a1 a2 b1 b2 p q 4), (Octahedra.hex2Pts a1 a2 b1 b2 p q 5)} : Set (ℝ × ℝ)))))⟩ (h2cell p q)
    (h2_open hH hc) (h2_vol hH hc)⟩

end H2

/-- **8-II, every member**: the right prism of every height over every strictly convex hexagon of the second family
fills space -/
theorem goldberg8IIfam_fillsSpace (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H)
    (hc : Octahedra.ConvexPos6 (Octahedra.hex2Pts a1 a2 b1 b2 p q)) :
    FillsSpace (Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) :=
  h2_fillsSpace hH (cp6_of_pos _ hc)

/-- **the hypotheses are met**: a member -/
example : FillsSpace (Octahedra.hexPrism (Octahedra.hex2Pts (-1) (-2) (-1) (-3) 3 4) 1) :=
  goldberg8IIfam_fillsSpace _ _ _ _ _ _ _ one_pos (by
    intro i j h1 h2
    fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (simp [Octahedra.hex2Pts]; norm_num))

end GoldbergRevisited
