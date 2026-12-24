"""Part IV (24 Dec 2026): writes GoldbergRevisited/P4HexChart.lean, the charts at the points of a convex hexagon and the
local cover of a hexagon tiling in which three tiles meet at every corner. The index bookkeeping (24 convexity
quantities, six sides, six corners) is generated; the proofs follow PentaChart.lean and PrismVolume.lean.
Usage: gen_hexchart.py [outdir]. With Claude (Anthropic)."""
import sys
out = sys.argv[1] if len(sys.argv) > 1 else '.'
V = lambda i: f'V{i % 6}'
w = lambda i: f'w{i % 6}'
T = lambda i, k: f'cr2 ({V(i + 1)} - {V(i)}) ({V(i + 1 + k)} - {V(i)})'
tn = lambda i, k: f't{4 * (i % 6) + k}'
ALLT = ', '.join(f't{j}' for j in range(1, 25))
VS = ' '.join(V(i) for i in range(6))
SET = '{' + ', '.join(V(i) for i in range(6)) + '}'
def rotl(lst, r): return lst[r:] + lst[:r]
L = []
A = L.append
A('''module

public import GoldbergRevisited.PentaChart
public import GoldbergRevisited.PrismLift
public import GoldbergRevisited.P4Frame
public import GoldbergRevisited.Statement

@[expose] public section

/-!
# Charts at the points of a convex hexagon, and tilings by hexagons in which three tiles meet at every corner

The hexagon analogue of `PentaChart.lean` and of the fan of `PrismVolume.lean`: barycentric weights (`hull6_weights`),
the interior chart (`int_chart6`), the chart at a point inside a side (`edge_chart6`), the fan of four triangles
(`fan6`) and the volume of the right prism (`prism6_volume_le`).

`HexStar` collects what a tiling by convex hexagons with three tiles at every corner gives round one tile `P` with
corners `V0 … V5`: the tile `N i` across the side `V i V (i+1)`, and at the corner `V i` the far end `X i` of the third
edge, which the tiles `N (i-1)` and `N i` share. Then every point of `P` has a ball in the union (`hex_chart`), and the
right prisms over the tiles, repeated along the axis, cover a ball round each of their points (`hex_open`); with the
volume count this is a tiling (`tiling_of_local_cover`, or `tiling_of_frame_open` in an oblique frame). The file is
written by `scripts/gen_hexchart.py` (the index bookkeeping is generated). With Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

section HexChart
''')
A('/-- strictly convex position of six points, counter-clockwise, as 24 inequalities: each point lies strictly to the left\nof every side it is not on -/')
A(f'def CP6 ({VS} : ℝ × ℝ) : Prop :=\n  ' + ' ∧\n  '.join(' ∧ '.join('0 < ' + T(i, k) for k in range(1, 5)) for i in range(6)) + '\n')
A(f'''theorem cp6_of_pos (V : Fin 6 → ℝ × ℝ) (h : Octahedra.ConvexPos6 V) : CP6 (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) :=
  ⟨''' + ', '.join(f'h {i} {(i + 1 + k) % 6} (by decide) (by decide)' for i in range(6) for k in range(1, 5)) + '⟩\n')
A(f'''theorem CP6.rot {{{VS} : ℝ × ℝ}} (h : CP6 {VS}) : CP6 {' '.join(V(i + 1) for i in range(6))} := by
  obtain ⟨{ALLT}⟩ := h
  exact ⟨{', '.join(f't{(j + 3) % 24 + 1}' for j in range(1, 25))}⟩
''')
ws = [w(i) for i in range(6)]
comb = lambda r=0: ' + '.join(f'{w(i + r)} • {V(i + r)}' for i in range(6))
def unit(i): return ', '.join('1' if j == i else '0' for j in range(6))
A(f'''/-- **barycentric weights** of a point of the convex hull of six points -/
theorem hull6_weights {{{VS} y : ℝ × ℝ}} (hy : y ∈ convexHull ℝ ({SET} : Set (ℝ × ℝ))) :
    ∃ {' '.join(ws)} : ℝ, {' ∧ '.join(f'0 ≤ {x}' for x in ws)} ∧ {' + '.join(ws)} = 1 ∧
      y = {comb()} := by
  have key : convexHull ℝ ({SET} : Set (ℝ × ℝ)) ⊆ {{y | ∃ {' '.join(ws)} : ℝ, {' ∧ '.join(f'0 ≤ {x}' for x in ws)} ∧
      {' + '.join(ws)} = 1 ∧ y = {comb()}}} := by
    apply convexHull_min
    · intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl''')
for i in range(6):
    A(f'      · exact ⟨{unit(i)}, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩')
A(f'''    · rintro _ ⟨{', '.join(ws)}, h0, h1, h2, h3, h4, h5, hs, rfl⟩ _ ⟨v0, v1, v2, v3, v4, v5, k0, k1, k2, k3, k4, k5, ks, rfl⟩
        a b ha hb hab
      refine ⟨{', '.join(f'a * w{i} + b * v{i}' for i in range(6))},
        by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
        by linear_combination a * hs + b * ks + hab, ?_⟩
      ext <;> simp [smul_eq_mul] <;> ring
  exact key hy

/-- the cone at `y` between two consecutive corners, as weights times convexity quantities -/
theorem cone_weights6 ({VS} : ℝ × ℝ) {{{' '.join(ws)} : ℝ}} (hs : {' + '.join(ws)} = 1) :
    cr2 (V0 - ({comb()})) (V1 - ({comb()})) =
      w2 * {T(0, 1)} + w3 * {T(0, 2)} + w4 * {T(0, 3)} + w5 * {T(0, 4)} := by
  have e : w0 = 1 - w1 - w2 - w3 - w4 - w5 := by linarith
  subst e
  simp only [cr2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **the interior chart** -/
theorem int_chart6 {{U P : Set (ℝ × ℝ)}} {{{VS} : ℝ × ℝ}} (hc : CP6 {VS}) (hPU : P ⊆ U)
    (cP : Convex ℝ P) {' '.join(f'(p{i} : V{i} ∈ P)' for i in range(6))}
    {{{' '.join(ws)} : ℝ}} {' '.join(f'(h{i} : 0 ≤ w{i})' for i in range(6))}
    (hs : {' + '.join(ws)} = 1) (hyP : {comb()} ∈ P)
    {' '.join(f'(e{i} : 0 < {w(i + 2)} ∨ 0 < {w(i + 3)} ∨ 0 < {w(i + 4)} ∨ 0 < {w(i + 5)})' for i in range(6))} :
    ∃ ε > 0, ∀ y' : ℝ × ℝ, ‖y' - ({comb()})‖ < ε → y' ∈ U := by
  obtain ⟨{ALLT}⟩ := hc
  set y := {comb()} with hy
  have pos4 : ∀ a b c d x y z u : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 < x → 0 < y → 0 < z → 0 < u →
      (0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d) → 0 < a * x + b * y + c * z + d * u := by
    intro a b c d x y z u ha hb hc hd hx hy hz hu h
    rcases h with h | h | h | h
    · have := mul_pos h hx; positivity
    · have := mul_pos h hy; positivity
    · have := mul_pos h hz; positivity
    · have := mul_pos h hu; positivity''')
for r in range(1, 6):
    A(f'  have y{r} : y = {comb(r)} := by rw [hy]; abel')
for r in range(6):
    rw = 'hy' if r == 0 else f'y{r}'
    hsp = 'hs' if r == 0 else '(by linarith)'
    A(f'''  have c{r} : 0 < cr2 ({V(r)} - y) ({V(r + 1)} - y) := by
    rw [{rw}, cone_weights6 {' '.join(V(i + r) for i in range(6))} {hsp}]
    exact pos4 _ _ _ _ _ _ _ _ h{(r + 2) % 6} h{(r + 3) % 6} h{(r + 4) % 6} h{(r + 5) % 6} {tn(r, 1)} {tn(r, 2)} {tn(r, 3)} {tn(r, 4)} e{r}''')
A(f'''  have toV : ∀ V : ℝ × ℝ, y + (1 : ℝ) • (V - y) = V := fun V => by rw [one_smul]; abel
  apply chart_cover (n := 5) ![{', '.join(f'V{i} - y' for i in range(6))}]
  · intro j; fin_cases j''')
for r in range(6): A(f'    · exact c{r}')
A(f'''  · intro d
    refine cones_cover_of_balanced _ ![{', '.join(ws)}] (by intro i; fin_cases i <;> simpa) ?_ ?_ d
    · simp [Fin.sum_univ_six]; linarith
    · have e : w0 = 1 - w1 - w2 - w3 - w4 - w5 := by linarith
      ext <;> simp [Fin.sum_univ_six, hy, e] <;> ring
  · intro j; fin_cases j''')
for r in range(6):
    A(f'    · exact ⟨P, hPU, cP, hyP, ⟨1, one_pos, by simpa using (toV {V(r)}).symm ▸ p{r}⟩, ⟨1, one_pos, by simpa using (toV {V(r + 1)}).symm ▸ p{(r + 1) % 6}⟩⟩')
SIMP = 'simp only [hy, cr2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,\n        smul_eq_mul]; ring'
A(f'''
/-- **the edge chart**: a point strictly inside the side `V0 V1`, the neighbour `N` across it -/
theorem edge_chart6 {{U P N : Set (ℝ × ℝ)}} {{{VS} Z : ℝ × ℝ}} (hc : CP6 {VS}) (hPU : P ⊆ U)
    (cP : Convex ℝ P) {' '.join(f'(p{i} : V{i} ∈ P)' for i in range(6))}
    (hNU : N ⊆ U) (cN : Convex ℝ N) (n0 : V0 ∈ N) (n1 : V1 ∈ N) (nZ : Z ∈ N) (hZ : cr2 (V1 - V0) (Z - V0) < 0)
    {{t : ℝ}} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ ε > 0, ∀ y' : ℝ × ℝ, ‖y' - (V0 + t • (V1 - V0))‖ < ε → y' ∈ U := by
  obtain ⟨{ALLT}⟩ := hc
  set y := V0 + t • (V1 - V0) with hy
  have c0 : 0 < cr2 (V1 - y) (V2 - y) := by
    have : cr2 (V1 - y) (V2 - y) = (1 - t) * {T(1, 4)} := by
      {SIMP}
    rw [this]; exact mul_pos (by linarith) {tn(1, 4)}''')
for r in (2, 3, 4):
    A(f'''  have c{r - 1} : 0 < cr2 ({V(r)} - y) ({V(r + 1)} - y) := by
    have : cr2 ({V(r)} - y) ({V(r + 1)} - y) = (1 - t) * {T(r, 5 - r)} + t * {T(r, 6 - r)} := by
      {SIMP}
    rw [this]; have := mul_pos ht0 {tn(r, 6 - r)}; have : 0 ≤ (1 - t) * {T(r, 5 - r)} := mul_nonneg (by linarith) {tn(r, 5 - r)}.le
    linarith''')
A(f'''  have c4 : 0 < cr2 (V5 - y) (V0 - y) := by
    have : cr2 (V5 - y) (V0 - y) = t * {T(5, 1)} := by
      {SIMP}
    rw [this]; exact mul_pos ht0 {tn(5, 1)}
  have c5 : 0 < cr2 (V0 - y) (Z - y) := by
    have : cr2 (V0 - y) (Z - y) = t * -cr2 (V1 - V0) (Z - V0) := by
      {SIMP}
    rw [this]; exact mul_pos ht0 (by linarith)
  have c6 : 0 < cr2 (Z - y) (V1 - y) := by
    have : cr2 (Z - y) (V1 - y) = (1 - t) * -cr2 (V1 - V0) (Z - V0) := by
      {SIMP}
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have yP : y ∈ P := seg_mem cP p0 p1 ht0.le ht1.le rfl
  have yN : y ∈ N := seg_mem cN n0 n1 ht0.le ht1.le rfl
  have toV : ∀ V : ℝ × ℝ, y + (1 : ℝ) • (V - y) = V := fun V => by rw [one_smul]; abel
  apply chart_cover (n := 6) ![V1 - y, V2 - y, V3 - y, V4 - y, V5 - y, V0 - y, Z - y]
  · intro j; fin_cases j
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
  · intro d
    refine cones_cover_of_balanced _ ![t, 0, 0, 0, 0, 1 - t, 0]
      (by intro i; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_succ]) ?_ d
    ext <;> simp [Fin.sum_univ_succ, hy] <;> ring
  · intro j; fin_cases j''')
for r in range(1, 6):
    A(f'    · exact ⟨P, hPU, cP, yP, ⟨1, one_pos, by simpa using (toV {V(r)}).symm ▸ p{r}⟩, ⟨1, one_pos, by simpa using (toV {V(r + 1)}).symm ▸ p{(r + 1) % 6}⟩⟩')
A('''    · exact ⟨N, hNU, cN, yN, ⟨1, one_pos, by simpa using (toV V0).symm ▸ n0⟩, ⟨1, one_pos, by simpa using (toV Z).symm ▸ nZ⟩⟩
    · exact ⟨N, hNU, cN, yN, ⟨1, one_pos, by simpa using (toV Z).symm ▸ nZ⟩, ⟨1, one_pos, by simpa using (toV V1).symm ▸ n1⟩⟩

/-- **the corner chart**: three convex tiles round `y`, between the points `D0`, `D1`, `D2` -/
theorem corner_chart3 {U Q0 Q1 Q2 : Set (ℝ × ℝ)} {y D0 D1 D2 : ℝ × ℝ} (c0 : 0 < cr2 (D0 - y) (D1 - y))
    (c1 : 0 < cr2 (D1 - y) (D2 - y)) (c2 : 0 < cr2 (D2 - y) (D0 - y)) (h0 : Q0 ⊆ U) (h1 : Q1 ⊆ U) (h2 : Q2 ⊆ U)
    (v0 : Convex ℝ Q0) (v1 : Convex ℝ Q1) (v2 : Convex ℝ Q2) (y0 : y ∈ Q0) (y1 : y ∈ Q1) (y2 : y ∈ Q2)
    (a0 : D0 ∈ Q0) (b0 : D1 ∈ Q0) (a1 : D1 ∈ Q1) (b1 : D2 ∈ Q1) (a2 : D2 ∈ Q2) (b2 : D0 ∈ Q2) :
    ∃ ε > 0, ∀ y' : ℝ × ℝ, ‖y' - y‖ < ε → y' ∈ U := by
  have toV : ∀ V : ℝ × ℝ, y + (1 : ℝ) • (V - y) = V := fun V => by rw [one_smul]; abel
  apply chart_cover (n := 2) ![D0 - y, D1 - y, D2 - y]
  · intro j; fin_cases j
    · exact c0
    · exact c1
    · exact c2
  · intro d; exact dir3 c0 c1 c2 d
  · intro j; fin_cases j
    · exact ⟨Q0, h0, v0, y0, ⟨1, one_pos, by simpa using (toV D0).symm ▸ a0⟩, ⟨1, one_pos, by simpa using (toV D1).symm ▸ b0⟩⟩
    · exact ⟨Q1, h1, v1, y1, ⟨1, one_pos, by simpa using (toV D1).symm ▸ a1⟩, ⟨1, one_pos, by simpa using (toV D2).symm ▸ b1⟩⟩
    · exact ⟨Q2, h2, v2, y2, ⟨1, one_pos, by simpa using (toV D2).symm ▸ a2⟩, ⟨1, one_pos, by simpa using (toV D0).symm ▸ b2⟩⟩
''')
# fan6
A(f'''/-- **the fan**: a point of a convex hexagon lies in one of the four triangles fanned from its first corner -/
theorem fan6 {{{VS} p : ℝ × ℝ}} (hc : CP6 {VS})
    (hp : p ∈ convexHull ℝ ({SET} : Set (ℝ × ℝ))) :
    p ∈ convexHull ℝ ({{V0, V1, V2}} : Set (ℝ × ℝ)) ∨ p ∈ convexHull ℝ ({{V0, V2, V3}} : Set (ℝ × ℝ)) ∨
      p ∈ convexHull ℝ ({{V0, V3, V4}} : Set (ℝ × ℝ)) ∨ p ∈ convexHull ℝ ({{V0, V4, V5}} : Set (ℝ × ℝ)) := by
  obtain ⟨{ALLT}⟩ := hc
  obtain ⟨{', '.join(ws)}, h0, h1, h2, h3, h4, h5, hs, rfl⟩ := hull6_weights hp
  set p := {comb()} with hpdef''')
for i in range(6):
    a, b = V(i), V(i + 1)
    A(f'''  have s{i} : 0 ≤ cr2 ({b} - {a}) (p - {a}) := by
    have : cr2 ({b} - {a}) (p - {a}) = {w(i + 2)} * {T(i, 1)} + {w(i + 3)} * {T(i, 2)} + {w(i + 4)} * {T(i, 3)} + {w(i + 5)} * {T(i, 4)} := by
      simp only [hpdef, cr2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      linear_combination (({b}.1 - {a}.1) * {a}.2 - ({b}.2 - {a}.2) * {a}.1) * hs
    rw [this]; positivity''')
A('''  have tri : ∀ X Y Z : ℝ × ℝ, 0 < cr2 (Y - X) (Z - X) → 0 ≤ cr2 (p - X) (Z - X) → 0 ≤ cr2 (Y - X) (p - X) →
      0 ≤ cr2 (Z - Y) (p - Y) → p ∈ convexHull ℝ ({X, Y, Z} : Set (ℝ × ℝ)) := by
    intro X Y Z hT hb hg ha
    set T := cr2 (Y - X) (Z - X)
    have hne : T ≠ 0 := hT.ne'
    have hsum : cr2 (Z - Y) (p - Y) / T + cr2 (p - X) (Z - X) / T + cr2 (Y - X) (p - X) / T = 1 := by
      rw [← add_div, ← add_div, div_eq_one_iff_eq hne]
      simp only [T, cr2, Prod.fst_sub, Prod.snd_sub]; ring
    have := mem_hull3 X Y Z (div_nonneg ha hT.le) (div_nonneg hb hT.le) (div_nonneg hg hT.le) hsum
    convert this using 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;>
      simp only [T, cr2, Prod.fst_sub, Prod.snd_sub] <;> ring
  have neg : ∀ X : ℝ × ℝ, cr2 (p - V0) (X - V0) = -cr2 (X - V0) (p - V0) := fun X => by simp only [cr2]; ring
  have hT2 : 0 < cr2 (V2 - V0) (V3 - V0) := by
    have : cr2 (V2 - V0) (V3 - V0) = cr2 (V3 - V2) (V0 - V2) := by simp only [cr2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact t11
  have hT3 : 0 < cr2 (V3 - V0) (V4 - V0) := by
    have : cr2 (V3 - V0) (V4 - V0) = cr2 (V4 - V3) (V0 - V3) := by simp only [cr2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact t14
  have hT4 : 0 < cr2 (V4 - V0) (V5 - V0) := by
    have : cr2 (V4 - V0) (V5 - V0) = cr2 (V5 - V4) (V0 - V4) := by simp only [cr2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact t17
  by_cases k1 : cr2 (V2 - V0) (p - V0) ≤ 0
  · exact Or.inl (tri V0 V1 V2 t1 (by rw [neg]; linarith) s0 s1)
  push Not at k1
  by_cases k2 : cr2 (V3 - V0) (p - V0) ≤ 0
  · exact Or.inr (Or.inl (tri V0 V2 V3 hT2 (by rw [neg]; linarith) k1.le s2))
  push Not at k2
  by_cases k3 : cr2 (V4 - V0) (p - V0) ≤ 0
  · exact Or.inr (Or.inr (Or.inl (tri V0 V3 V4 hT3 (by rw [neg]; linarith) k2.le s3)))
  push Not at k3
  refine Or.inr (Or.inr (Or.inr (tri V0 V4 V5 hT4 ?_ k3.le s4)))
  have : cr2 (p - V0) (V5 - V0) = cr2 (V0 - V5) (p - V5) := by simp only [cr2, Prod.fst_sub, Prod.snd_sub]; ring
  rw [this]; exact s5
''')
FAN = 'cr2 (V1 - V0) (V2 - V0) + cr2 (V2 - V0) (V3 - V0) + cr2 (V3 - V0) (V4 - V0) + cr2 (V4 - V0) (V5 - V0)'
PR = f'convexHull ℝ (liftP 0 \'\' ({SET} : Set (ℝ × ℝ)) ∪ liftP H \'\' {SET})'
A(f'''/-- **the volume of a right prism over a convex hexagon**: at most its height times the hexagon's area (half the fan's
four cross products) -/
theorem prism6_volume_le {{{VS} : ℝ × ℝ}} (hc : CP6 {VS}) {{H : ℝ}} (hH : 0 < H) :
    volume ({PR}) ≤
      ENNReal.ofReal (({FAN}) * H / 2) := by
  have hc' := hc
  obtain ⟨{ALLT}⟩ := hc'
  have hT1 : 0 < cr2 (V1 - V0) (V2 - V0) := t1
  have hT2 : 0 < cr2 (V2 - V0) (V3 - V0) := by
    have : cr2 (V2 - V0) (V3 - V0) = cr2 (V3 - V2) (V0 - V2) := by simp only [cr2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact t11
  have hT3 : 0 < cr2 (V3 - V0) (V4 - V0) := by
    have : cr2 (V3 - V0) (V4 - V0) = cr2 (V4 - V3) (V0 - V3) := by simp only [cr2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact t14
  have hT4 : 0 < cr2 (V4 - V0) (V5 - V0) := by
    have : cr2 (V4 - V0) (V5 - V0) = cr2 (V5 - V4) (V0 - V4) := by simp only [cr2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact t17
  have hsub : {PR} ⊆
      triPrism V0 V1 V2 H ∪ triPrism V0 V2 V3 H ∪ triPrism V0 V3 V4 H ∪ triPrism V0 V4 V5 H := by
    intro v hv
    obtain ⟨hp, h0, h1⟩ := prism_proj hH.le hv
    rcases fan6 hc hp with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h, h0, h1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h, h0, h1⟩))
    · exact Or.inl (Or.inr ⟨h, h0, h1⟩)
    · exact Or.inr ⟨h, h0, h1⟩
  calc _ ≤ volume (triPrism V0 V1 V2 H ∪ triPrism V0 V2 V3 H ∪ triPrism V0 V3 V4 H ∪ triPrism V0 V4 V5 H) :=
        measure_mono hsub
    _ ≤ volume (triPrism V0 V1 V2 H) + volume (triPrism V0 V2 V3 H) + volume (triPrism V0 V3 V4 H) +
          volume (triPrism V0 V4 V5 H) :=
        (measure_union_le _ _).trans (by
          gcongr
          exact (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
    _ ≤ ENNReal.ofReal (|cr2 (V1 - V0) (V2 - V0)| * H / 2) + ENNReal.ofReal (|cr2 (V2 - V0) (V3 - V0)| * H / 2) +
          ENNReal.ofReal (|cr2 (V3 - V0) (V4 - V0)| * H / 2) + ENNReal.ofReal (|cr2 (V4 - V0) (V5 - V0)| * H / 2) := by
        gcongr <;> exact triPrism_volume_le _ _ _ hH
    _ = _ := by
        rw [abs_of_pos hT1, abs_of_pos hT2, abs_of_pos hT3, abs_of_pos hT4,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
''')
NS = ' '.join(f'N{i}' for i in range(6)); XS = ' '.join(f'X{i}' for i in range(6))
A(f'''/-- the tile `N` across a side `Va Vb` of the hexagon, inside `W`; it holds the far ends `Xa`, `Xb` of the third edges
at `Va` and `Vb` -/
structure HexNb (W N : Set (ℝ × ℝ)) (Va Vb Xa Xb : ℝ × ℝ) : Prop where
  sub : N ⊆ W
  cv : Convex ℝ N
  va : Va ∈ N
  vb : Vb ∈ N
  xa : Xa ∈ N
  xb : Xb ∈ N

/-- a convex hexagon `P` with the six tiles across its sides, three tiles at every corner -/
structure HexStar (W P : Set (ℝ × ℝ)) ({VS} : ℝ × ℝ) ({NS} : Set (ℝ × ℝ)) ({XS} : ℝ × ℝ) : Prop where
  hc : CP6 {VS}
  pW : P ⊆ W
  cP : Convex ℝ P''')
for i in range(6): A(f'  p{i} : V{i} ∈ P')
for i in range(6): A(f'  n{i} : HexNb W N{i} V{i} V{(i + 1) % 6} X{i} X{(i + 1) % 6}')
for i in range(6): A(f'  a{i} : 0 < cr2 ({V(i - 1)} - V{i}) (X{i} - V{i})')
for i in range(6): A(f'  b{i} : 0 < cr2 (X{i} - V{i}) ({V(i + 1)} - V{i})')
ALLV = f'{{W P : Set (ℝ × ℝ)}} {{{VS} : ℝ × ℝ}} {{{NS} : Set (ℝ × ℝ)}} {{{XS} : ℝ × ℝ}}'
r1 = lambda pre: ' '.join(f'{pre}{(i + 1) % 6}' for i in range(6))
A(f'''
theorem HexStar.rot {ALLV}
    (S : HexStar W P {VS} {NS} {XS}) : HexStar W P {r1('V')} {r1('N')} {r1('X')} :=
  ⟨S.hc.rot, S.pW, S.cP, {', '.join(f'S.p{(i + 1) % 6}' for i in range(6))}, {', '.join(f'S.n{(i + 1) % 6}' for i in range(6))},
    {', '.join(f'S.a{(i + 1) % 6}' for i in range(6))}, {', '.join(f'S.b{(i + 1) % 6}' for i in range(6))}⟩

theorem hexBall_center {{U : Set (ℝ × ℝ)}} {{y z : ℝ × ℝ}} (h : y = z) (hz : ∃ ε > 0, ∀ y' : ℝ × ℝ, ‖y' - z‖ < ε → y' ∈ U) :
    ∃ ε > 0, ∀ y' : ℝ × ℝ, ‖y' - y‖ < ε → y' ∈ U := h ▸ hz

/-- the corner `V0` and the side from it to `V1`, without `V1` -/
theorem hex_side {ALLV}
    (S : HexStar W P {VS} {NS} {XS}) {{u v : ℝ}} (hu : 0 < u) (hv : 0 ≤ v) (hs : u + v = 1) :
    ∃ ε > 0, ∀ y' : ℝ × ℝ, ‖y' - (u • V0 + v • V1)‖ < ε → y' ∈ W := by
  obtain ⟨{ALLT}⟩ := S.hc
  by_cases k : v = 0
  · subst k
    have : u = 1 := by linarith
    subst this
    refine hexBall_center (z := V0) (by ext <;> simp) ?_
    exact corner_chart3 (D0 := V1) (D1 := V5) (D2 := X0) (Q0 := P) (Q1 := N5) (Q2 := N0) t4 S.a0 S.b0 S.pW S.n5.sub
      S.n0.sub S.cP S.n5.cv S.n0.cv S.p0 S.n5.vb S.n0.va S.p1 S.p5 S.n5.va S.n5.xb S.n0.xa S.n0.vb
  · have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm k)
    have : u = 1 - v := by linarith
    subst this
    refine hexBall_center (z := V0 + v • (V1 - V0)) (by ext <;> simp <;> ring) ?_
    refine edge_chart6 (N := N0) (Z := X0) S.hc S.pW S.cP S.p0 S.p1 S.p2 S.p3 S.p4 S.p5 S.n0.sub S.n0.cv S.n0.va S.n0.vb
      S.n0.xa ?_ hv' (by linarith)
    have e : cr2 (V1 - V0) (X0 - V0) = -cr2 (X0 - V0) (V1 - V0) := by simp only [cr2]; ring
    rw [e]; linarith [S.b0]

theorem hex_e4 {{a b c d wi wj : ℝ}} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hi : 0 ≤ wi)
    (hs : wi + wj + a + b + c + d = 1) (n1 : ¬((a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧ 0 < wi))
    (n2 : ¬((b = 0 ∧ c = 0 ∧ d = 0 ∧ wi = 0) ∧ 0 < wj)) : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d := by
  by_contra hn
  simp only [not_or, not_lt] at hn
  obtain ⟨ha', hb', hc', hd'⟩ := hn
  have za := le_antisymm ha' ha
  have zb := le_antisymm hb' hb
  have zc := le_antisymm hc' hc
  have zd := le_antisymm hd' hd
  by_cases hw : 0 < wi
  · exact n1 ⟨⟨za, zb, zc, zd⟩, hw⟩
  · have zi : wi = 0 := le_antisymm (not_lt.1 hw) hi
    exact n2 ⟨⟨zb, zc, zd, zi⟩, by linarith⟩

set_option maxHeartbeats 2000000 in
/-- **every point of the hexagon has a ball in the union** -/
theorem hex_chart {ALLV}
    (S : HexStar W P {VS} {NS} {XS}) {{y : ℝ × ℝ}}
    (hy : y ∈ convexHull ℝ ({SET} : Set (ℝ × ℝ))) : ∃ ε > 0, ∀ y' : ℝ × ℝ, ‖y' - y‖ < ε → y' ∈ W := by
  have hyP : y ∈ P := by
    refine convexHull_min ?_ S.cP hy
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [S.p0, S.p1, S.p2, S.p3, S.p4, S.p5]
  obtain ⟨{', '.join(ws)}, h0, h1, h2, h3, h4, h5, hs, rfl⟩ := hull6_weights hy''')
rots = ['S', 'S.rot', 'S.rot.rot', 'S.rot.rot.rot', 'S.rot.rot.rot.rot', 'S.rot.rot.rot.rot.rot']
for i in range(6):
    A(f'''  by_cases c{i} : ({w(i + 2)} = 0 ∧ {w(i + 3)} = 0 ∧ {w(i + 4)} = 0 ∧ {w(i + 5)} = 0) ∧ 0 < {w(i)}
  · obtain ⟨⟨rfl, rfl, rfl, rfl⟩, hpos⟩ := c{i}
    refine hexBall_center ?_ (hex_side {rots[i]} hpos h{(i + 1) % 6} (by linarith))
    ext <;> simp{' <;> ring' if i == 5 else ''}''')
A(f'''  refine int_chart6 S.hc S.pW S.cP S.p0 S.p1 S.p2 S.p3 S.p4 S.p5 h0 h1 h2 h3 h4 h5 hs hyP
    {' '.join(f"(hex_e4 h{(i + 2) % 6} h{(i + 3) % 6} h{(i + 4) % 6} h{(i + 5) % 6} h{i} (by linarith) c{i} c{(i + 1) % 6})" for i in range(6))}

/-- the union of the lattice translates of the copies `f k '' Q` -/
def hexU {{ι : Type}} (f : ι → Space → Space) (b : Fin 3 → Space) (Q : Set Space) : Set Space :=
  ⋃ k, ⋃ x : Fin 3 → ℤ, latR b x +ᵥ f k '' Q

/-- the plane points whose whole vertical line lies in `U` -/
def colW (U : Set Space) : Set (ℝ × ℝ) := {{p | ∀ w : Space, (w 0, w 1) = p → w ∈ U}}

theorem ball_transport {{U : Set Space}} {{f finv : Space → Space}} (hfinv : Continuous finv) (hf : ∀ w, f (finv w) = w)
    {{v0 z : Space}} {{ε : ℝ}} (hU : ∀ u ∈ Metric.ball v0 ε, f u ∈ U) (hv : finv z = v0) (hε : 0 < ε) :
    ∃ ε' > 0, Metric.ball z ε' ⊆ U := by
  have hO : IsOpen (finv ⁻¹' Metric.ball v0 ε) := Metric.isOpen_ball.preimage hfinv
  have hz : z ∈ finv ⁻¹' Metric.ball v0 ε := by
    show finv z ∈ Metric.ball v0 ε
    rw [hv]; exact Metric.mem_ball_self hε
  obtain ⟨ε', hε', hsub⟩ := Metric.isOpen_iff.1 hO z hz
  refine ⟨ε', hε', fun w hw => ?_⟩
  have := hU _ (hsub hw)
  rwa [hf w] at this

/-- **the prisms over the tiles cover a ball round each of their points**, when the union is kept by the motions -/
theorem hex_open {{ι : Type}} {{{VS} : ℝ × ℝ}} {{{NS} : Set (ℝ × ℝ)}} {{{XS} : ℝ × ℝ}} {{H : ℝ}} (hH : 0 < H)
    (f : ι → Space → Space) (b : Fin 3 → Space)
    (hf : ∀ k, ∃ finv : Space → Space, Continuous finv ∧ (∀ w, f k (finv w) = w) ∧ ∀ w, finv (f k w) = w)
    (S : HexStar (colW (hexU f b ({PR}))) (convexHull ℝ {SET}) {VS} {NS} {XS})
    (hinv : ∀ k (x : Fin 3 → ℤ) (v : Space), v ∈ hexU f b ({PR}) →
      latR b x +ᵥ f k v ∈ hexU f b ({PR})) :
    ∀ z ∈ hexU f b ({PR}), ∃ ε > 0,
      Metric.ball z ε ⊆ hexU f b ({PR}) := by
  intro z hz
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  obtain ⟨x, hx⟩ := mem_iUnion.1 hk
  obtain ⟨_, ⟨v0, hv0, rfl⟩, rfl⟩ := Set.mem_vadd_set.1 hx
  obtain ⟨hp, -, -⟩ := prism_proj hH.le hv0
  obtain ⟨ε, hε, hb⟩ := hex_chart S hp
  have hball : Metric.ball v0 ε ⊆ hexU f b ({PR}) :=
    ball_of_column (W := colW (hexU f b ({PR}))) (fun w hw => hw w rfl) hb rfl
  obtain ⟨finv, hc, h1, h2⟩ := hf k
  refine ball_transport (f := fun u => latR b x +ᵥ f k u) (finv := fun w => finv (w - latR b x))
    (hc.comp (continuous_id.sub continuous_const)) (fun w => ?_) (fun u hu => hinv k x u (hball hu)) ?_ hε
  · show latR b x +ᵥ f k (finv (w - latR b x)) = w
    rw [h1, vadd_eq_add]; abel
  · show finv ((latR b x +ᵥ f k v0) - latR b x) = v0
    rw [vadd_eq_add, add_sub_cancel_left, h2]

end HexChart

/-- **a tiling found in the frame `E` from a local cover**: the frame copies cover a ball round each of their points and
their volumes add up to at most the covolume -/
theorem tiling_of_frame_open {{ι : Type}} [Fintype ι] [Nonempty ι] (E : Space ≃ₗ[ℝ] Space) {{b : Fin 3 → Space}}
    (hb : rdet (b 0) (b 1) (b 2) ≠ 0) {{P : Set Space}} (hPc : IsCompact P) (hPv : Convex ℝ P) (hPne : P.Nonempty)
    (h : ι → Space ≃ᵃ[ℝ] Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) (hconj : ∀ k z, g k (E z) = E (h k z))
    (hopen : ∀ z ∈ (⋃ k, ⋃ x : Fin 3 → ℤ, latR b x +ᵥ h k '' P), ∃ ε > 0,
      Metric.ball z ε ⊆ ⋃ k, ⋃ x : Fin 3 → ℤ, latR b x +ᵥ h k '' P)
    (hvol : ∑ k, volume (h k '' P) ≤ ENNReal.ofReal |rdet (b 0) (b 1) (b 2)|) :
    IsTiling (E '' P) (fun p : ι × (Fin 3 → ℤ) =>
      (g p.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR (fun i => E (b i)) p.2))) := by
  have hK : ∀ k, IsCompact (h k '' P) := fun k => hPc.image (h k).continuous_of_finiteDimensional
  have hcov := lattice_union_univ_of_open hb (fun k => h k '' P) hK ⟨Classical.arbitrary ι, hPne.image _⟩ hopen
  obtain ⟨hnull, hge⟩ := lattice_null_of_cover hb (fun k => h k '' P) hK hcov hvol
  exact tiling_of_frame E hb hPc hPv h g hconj hnull hge

end GoldbergRevisited
''')
open(f'{out}/P4HexChart.lean', 'w').write('\n'.join(L))
print('written', f'{out}/P4HexChart.lean', sum(x.count('\n') + 1 for x in L), 'lines')
