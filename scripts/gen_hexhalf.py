# Goldberg Revisited Part IV: write GoldbergRevisited/P4HexGableHalf.lean (8-I-s and 8-I-s-0 for every member: the halves of the
# prisms over the hexagons of the first family with a line of symmetry, by every plane through the 2-fold axis). With Claude (Anthropic).
HEAD = '''module

public import GoldbergRevisited.P4HexGableFam
public import GoldbergRevisited.P4HexPrisms
public import GoldbergRevisited.P4Images

@[expose] public section

/-!
# 8-I-s and 8-I-s-0: the halves of the symmetric prisms of the first family, every member

A hexagon of the first family with a line of symmetry is, up to a scaling of the two axes, the gabled unit square of
`P4HexGableFam.lean` with either the line `v = 1/2` as its mirror (apices `(p, 1 + e)`, `(p, -e)`: case A) or the line
`u = 1/2` (apices `(1/2, 1 + e1)`, `(1/2, -e2)`: case B). The right prism of height 1 over it has a 2-fold axis: the mirror
line at mid-height. The half-turn about it maps the prism to itself and exchanges the two sides of every plane through the
axis, so each half fills space (`fillsSpace_half_frame`), and so does its image under every `diag(a, b, c)`, which gives
every right prism over every such hexagon (the half-turn stays an isometry under a scaling of the axes).
-/

namespace GoldbergRevisited

open Set

theorem isCompact_hexGableFam (p q e1 e2 : ℝ) : IsCompact (Octahedra.hexGableFam p q e1 e2) := by
  unfold Octahedra.hexGableFam; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

theorem convex_hexGableFam (p q e1 e2 : ℝ) : Convex ℝ (Octahedra.hexGableFam p q e1 e2) := convex_convexHull ℝ _
'''
CASE = '''
/-! ## case @K -/

noncomputable def hs@KM : Fin 3 → Fin 3 → ℝ := @M

theorem hs@KM_h (z : Space) : matL hs@KM (matL hs@KM z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, hs@KM]

/-- the half-turn about the 2-fold axis of the prism over the gabled unit square -/
noncomputable def hs@K' : Space ≃ᵃ[ℝ] Space := affR hs@KM hs@KM hs@KM_h hs@KM_h @T0

theorem hs@K'_apply (z : Space) : hs@K' z = @APP := by
  ext i; fin_cases i <;> simp [hs@K', affR_coord, hs@KM] <;> ring

theorem hs@K'_inv (z : Space) : hs@K' (hs@K' z) = z := by
  ext i; fin_cases i <;> simp [hs@K'_apply]

theorem hs@KM_ortho : OrthoR hs@KM := by simp only [OrthoR, hs@KM]; norm_num

/-- the half-turn about the 2-fold axis of the scaled prism -/
noncomputable def hs@K (a b c : ℝ) : Space ≃ᵃⁱ[ℝ] Space := isoR hs@KM hs@KM_ortho @T1

theorem hs@K_conj {a b c : ℝ} (h : a * (b * c - 0 * 0) ≠ 0) (z : Space) : hs@K a b c (gE h z) = gE h (hs@K' z) := by
  simp only [gE_apply, hs@K'_apply]
  ext i; fin_cases i <;> simp [hs@K, hs@KM, isoR_coord] <;> ring

set_option maxHeartbeats 4000000 in
theorem hs@K'_sub (@PARS : ℝ) : hs@K' '' Octahedra.hexGableFam @ARGS ⊆ Octahedra.hexGableFam @ARGS := by
  rw [Octahedra.hexGableFam, image_hullA]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  apply subset_convexHull
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs@K'_apply] <;> norm_num

theorem hs@K'_P (@PARS : ℝ) : hs@K' '' Octahedra.hexGableFam @ARGS = Octahedra.hexGableFam @ARGS :=
  Set.Subset.antisymm (hs@K'_sub @PARS) (fun z hz => ⟨hs@K' z, hs@K'_sub @PARS ⟨z, hz, rfl⟩, hs@K'_inv z⟩)

/-- **8-I-s and 8-I-s-0, every member (case @K)**: the half of the prism by the plane through its 2-fold axis with normal `@N`, `(t, r) ≠ 0`, and its image under `diag(a, b, c)` -/
theorem hexGableHalf@K (@PARS t r : ℝ) @HYPS (hn : ¬ (t = 0 ∧ r = 0)) {a b c : ℝ} (h : a * (b * c - 0 * 0) ≠ 0) :
    FillsSpace (gE h '' (Octahedra.hexGableFam @ARGS ∩ {z | inner ℝ (@N : Space) z ≤ (t + r) / 2})) := by
  have hQ : FillsSpace ((gE h).toLinearEquiv '' Octahedra.hexGableFam @ARGS) := goldberg8Ifam_image @ARGS @HUSE (gE h)
  refine fillsSpace_half_frame (gE h).toLinearEquiv hQ (isCompact_hexGableFam _ _ _ _) (convex_hexGableFam _ _ _ _) hs@K' (hs@K a b c)
    (fun z => hs@K_conj h z) (hs@K'_P @PARS) hs@K'_inv ?_ _ ?_
  · intro h0
    apply hn
    have e0 := congrArg (fun w : Space => w @I) h0
    have e2 := congrArg (fun w : Space => w 2) h0
    simp at e0 e2
    exact ⟨e0, e2⟩
  · intro z
    simp only [inner3, hs@K'_apply]
    simp
    ring
'''
def case(K, **kw):
    s = CASE.replace('@K', K)
    for k, v in kw.items(): s = s.replace('@' + k, v)
    return s
out = HEAD
out += case('A', M='![![1, 0, 0], ![0, (-1), 0], ![0, 0, (-1)]]', T0='!₂[0, 1, 1]', T1='!₂[0, b, c]', APP='!₂[z 0, 1 - z 1, 1 - z 2]',
            PARS='p e', ARGS='p p e e', N='!₂[0, t, r]', I='1',
            HYPS='(hp0 : 0 < p) (hp1 : p < 1) (he : 0 < e)', HUSE='hp0 hp1 hp0 hp1 he he')
out += case('B', M='![![(-1), 0, 0], ![0, 1, 0], ![0, 0, (-1)]]', T0='!₂[1, 0, 1]', T1='!₂[a, 0, c]', APP='!₂[1 - z 0, z 1, 1 - z 2]',
            PARS='e1 e2', ARGS='(1 / 2) (1 / 2) e1 e2', N='!₂[t, 0, r]', I='0',
            HYPS='(he1 : 0 < e1) (he2 : 0 < e2)', HUSE='(by norm_num) (by norm_num) (by norm_num) (by norm_num) he1 he2')
out += '\nend GoldbergRevisited\n'
open('P4HexGableHalf.lean', 'w').write(out)
