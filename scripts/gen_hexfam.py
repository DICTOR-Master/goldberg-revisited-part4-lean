"""Part IV (24 Dec 2026): writes GoldbergRevisited/P4Hex2Fam.lean and P4Hex3Fam.lean: the right prisms over every convex
hexagon of the second family (group pgg) and of the third family (group p3) fill space. For each family the script
holds the normal form, the motions, the six tiles round the base tile and the far ends of the third edges at its six
corners; it checks every identity it writes at random rational parameters (exact arithmetic) before writing the proof,
which Lean then checks for all parameters. Usage: gen_hexfam.py [outdir]. With Claude (Anthropic)."""
import sys, random
from fractions import Fraction as Fr
out = sys.argv[1] if len(sys.argv) > 1 else '.'
random.seed(7)

def cr(u, v): return u[0] * v[1] - u[1] * v[0]
def sub(u, v): return (u[0] - v[0], u[1] - v[1])
ALLT = ', '.join(f't{j}' for j in range(1, 25))
ORTH = '(by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp)'

def build(fam):
    pre, params, pts, Xs, tiles, NM = fam['pre'], fam['params'], fam['pts'], fam['Xs'], fam['tiles'], fam['NM']
    PA = ' '.join(params)
    VN = [f'({fam["ptsdef"]} {PA} {i})' for i in range(6)]          # the corners, as Lean terms
    XN = [f'(({x}) : ℝ × ℝ)' for x in Xs]
    SET = '({' + ', '.join(VN) + '} : Set (ℝ × ℝ))'
    PR = f"convexHull ℝ (liftP 0 '' {SET} ∪ liftP H '' {SET})"
    # numeric model
    def env():
        return {q: Fr(random.randint(-9, 9), random.randint(1, 7)) for q in params}
    def P(e): return [tuple(Fr(c) for c in eval(s, {}, e)) for s in pts]
    def X(e): return [tuple(Fr(c) for c in eval(s, {}, e)) for s in Xs]
    pm = fam['pm']
    pre_v = []          # for tile i: preimages of V_i, V_{i+1}, X_i, X_{i+1}
    for i, (k, x0, x1) in enumerate(tiles):
        row = []
        for which in ('V', 'V1', 'X', 'X1'):
            found = None
            for j in range(6):
                ok = True
                for _ in range(4):
                    e = env(); Pv = P(e); Xv = X(e)
                    tgt = {'V': Pv[i], 'V1': Pv[(i + 1) % 6], 'X': Xv[i], 'X1': Xv[(i + 1) % 6]}[which]
                    if pm(e, k, x0, x1, Pv[j]) != tgt: ok = False; break
                if ok: found = j; break
            assert found is not None, (pre, 'no preimage', i, which)
            row.append(found)
        pre_v.append(row)
    # the corner inequalities: a_i = t(j, 4) with j the preimage of V_i in tile i-1, b_i with tile i
    def tq(Pv, j): return cr(sub(Pv[(j + 1) % 6], Pv[j]), sub(Pv[(j - 1) % 6], Pv[j]))
    aj, bj = [], []
    for i in range(6):
        ja = pre_v[(i - 1) % 6][1]; jb = pre_v[i][0]
        for _ in range(4):
            e = env(); Pv = P(e); Xv = X(e)
            assert cr(sub(Pv[(i - 1) % 6], Pv[i]), sub(Xv[i], Pv[i])) == tq(Pv, ja), (pre, 'a', i)
            assert cr(sub(Xv[i], Pv[i]), sub(Pv[(i + 1) % 6], Pv[i])) == tq(Pv, jb), (pre, 'b', i)
        aj.append(ja); bj.append(jb)
    for _ in range(4):
        e = env(); Pv = P(e)
        fan = sum(cr(sub(Pv[r], Pv[0]), sub(Pv[r + 1], Pv[0])) for r in range(1, 5))
        assert fan == fam['fan_num'](e), (pre, 'fan')
    T = lambda i, k: f'cr2 ({VN[(i + 1) % 6]} - {VN[i % 6]}) ({VN[(i + 1 + k) % 6]} - {VN[i % 6]})'
    L = []
    A = L.append
    A(fam['head'])
    A(fam['defs'])
    A(f'''/-- the union of all copies -/
def {pre}U ({PA} H : ℝ) : Set Space :=
  ⋃ k, ⋃ x : Fin 3 → ℤ, latR ({fam['lat']}) x +ᵥ {fam['cell']} k '' {PR}

/-- a plane copy of the hexagon -/
def {pre}PC ({PA} : ℝ) (k : Fin {NM}) (x0 x1 : ℤ) : Set (ℝ × ℝ) :=
  {fam['map']} k x0 x1 '' convexHull ℝ {SET}

variable {{{PA} H : ℝ}}

{fam['applies']}

theorem convex_{pre}PC (k : Fin {NM}) (x0 x1 : ℤ) : Convex ℝ ({pre}PC {PA} k x0 x1) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v, convex_convexHull ℝ _ hu hv ha hb hab, ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  ext <;> simp [{pre}map] <;> ring

theorem {pre}mem {{k : Fin {NM}}} {{x0 x1 : ℤ}} {{u V : ℝ × ℝ}} (hV : V ∈ {SET})
    (h : u = {fam['map']} k x0 x1 V) : u ∈ {pre}PC {PA} k x0 x1 :=
  h ▸ mem_image_of_mem _ (subset_convexHull ℝ _ hV)

/-- **columns**: every point over a plane copy lies in the union (the height reduced by the vertical lattice) -/
theorem {pre}_col (hH : 0 < H) (k : Fin {NM}) (x0 x1 : ℤ) (w : Space) (hw : (w 0, w 1) ∈ {pre}PC {PA} k x0 x1) :
    w ∈ {pre}U {PA} H := by
  obtain ⟨r, hr, he⟩ := hw
  have e0 := congrArg Prod.fst he
  have e1 := congrArg Prod.snd he
  simp only [{pre}map] at e0 e1
  set m := ⌊w 2 / H⌋ with hm
  have hm1 : (m : ℝ) * H ≤ w 2 := by
    have := Int.floor_le (w 2 / H); rwa [le_div_iff₀ hH] at this
  have hm2 : w 2 < ((m : ℝ) + 1) * H := by
    have := Int.lt_floor_add_one (w 2 / H); rwa [div_lt_iff₀ hH] at this
  have hv : !₂[r.1, r.2, w 2 - m * H] ∈ {PR} :=
    prism_mem hH hr (by linarith) (by nlinarith)
  refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨![x0, x1, m], ?_⟩⟩
  refine Set.mem_vadd_set.2 ⟨_, mem_image_of_mem _ hv, ?_⟩
  rw [{pre}cell_apply, {pre}lat]
  ext i; fin_cases i
  · simp [vadd_eq_add]; linarith
  · simp [vadd_eq_add]; linarith
  · simp [vadd_eq_add]; ring

theorem {pre}PC_sub_W (hH : 0 < H) (k : Fin {NM}) (x0 x1 : ℤ) : {pre}PC {PA} k x0 x1 ⊆ colW ({pre}U {PA} H) :=
  fun _ hu w hw => {pre}_col hH k x0 x1 w (hw ▸ hu)

theorem {pre}U_mem {{k : Fin {NM}}} (x : Fin 3 → ℤ) {{v0 w : Space}} (hv0 : v0 ∈ {PR})
    (hw : w = latR ({fam['lat']}) x +ᵥ {fam['cell']} k v0) : w ∈ {pre}U {PA} H :=
  mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨x, Set.mem_vadd_set.2 ⟨_, mem_image_of_mem _ hv0, hw.symm⟩⟩⟩

/-- the motions keep the union -/
theorem {pre}U_inv (k : Fin {NM}) (x : Fin 3 → ℤ) {{v : Space}} (hv : v ∈ {pre}U {PA} H) :
    latR ({fam['lat']}) x +ᵥ {fam['cell']} k v ∈ {pre}U {PA} H := by
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hv
  obtain ⟨x', hx'⟩ := mem_iUnion.1 hk'
  obtain ⟨_, ⟨v0, hv0, rfl⟩, rfl⟩ := Set.mem_vadd_set.1 hx'
  fin_cases k <;> fin_cases k\'''')
    for k in range(NM):
        for k2 in range(NM):
            kk, vec = fam['compose'](k, k2)
            # numeric check of the composition
            for _ in range(3):
                e = env(); x = [random.randint(-3, 3) for _ in range(2)]; x2 = [random.randint(-3, 3) for _ in range(2)]
                v = (Fr(random.randint(-5, 5), 3), Fr(random.randint(-5, 5), 7))
                lhs = pm(e, k, x[0], x[1], pm(e, k2, x2[0], x2[1], v))
                xx = fam['compose_num'](k, k2, x, x2)
                assert lhs == pm(e, kk, xx[0], xx[1], v), (pre, 'compose', k, k2)
            A(f'''  · exact {pre}U_mem (k := {kk}) ![{vec[0]}, {vec[1]}, x 2 + x' 2] hv0 (by
      simp only [{pre}cell_apply, {pre}lat]; ext i; fin_cases i <;> simp [vadd_eq_add, {fam['simps']}] <;> ring)''')
    A(f'''
/-! ## The six tiles round the base tile -/

/-- point identities: coordinates -/
macro "{pre}eq" : tactic => `(tactic| (ext <;> simp [{pre}map, {fam['simps']}, {fam['ptsdef']}] <;> ring))

/-- cone identities: coordinates -/
macro "{pre}cr" : tactic => `(tactic| (simp [cr2, {fam['ptsdef']}] <;> ring))

theorem {pre}_fan : {T(0, 1)} + cr2 ({VN[2]} - {VN[0]}) ({VN[3]} - {VN[0]}) +
    cr2 ({VN[3]} - {VN[0]}) ({VN[4]} - {VN[0]}) + cr2 ({VN[4]} - {VN[0]}) ({VN[5]} - {VN[0]}) = {fam['fan']} := by
  {pre}cr

set_option maxHeartbeats 2000000 in
/-- **the star of the base tile**: the tile across each side, and the third edge at each corner -/
theorem {pre}_star (hH : 0 < H) (hc : CP6 {' '.join(VN)}) :
    HexStar (colW ({pre}U {PA} H)) (convexHull ℝ {SET}) {' '.join(VN)}
      {' '.join(f'({pre}PC {PA} {k} ({x0}) ({x1}))' for k, x0, x1 in tiles)}
      {' '.join(XN)} := by
  have hc' := hc
  obtain ⟨{ALLT}⟩ := hc\'''')
    A(f'''  refine ⟨hc, fun y hy => {pre}PC_sub_W hH 0 0 0 ⟨y, hy, by ext <;> simp [{pre}map, {fam['simps']}]⟩, convex_convexHull ℝ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩''')
    for i in range(6):
        A(f'  · exact subset_convexHull ℝ _ (by simp)')
    for i, (k, x0, x1) in enumerate(tiles):
        j = pre_v[i]
        A(f'''  · exact ⟨{pre}PC_sub_W hH {k} ({x0}) ({x1}), convex_{pre}PC {k} ({x0}) ({x1}),
      {pre}mem (V := {VN[j[0]]}) (by simp) (by {pre}eq), {pre}mem (V := {VN[j[1]]}) (by simp) (by {pre}eq),
      {pre}mem (V := {VN[j[2]]}) (by simp) (by {pre}eq), {pre}mem (V := {VN[j[3]]}) (by simp) (by {pre}eq)⟩''')
    for i in range(6):
        j = aj[i]
        A(f'''  · have e : cr2 ({VN[(i - 1) % 6]} - {VN[i]}) ({XN[i]} - {VN[i]}) = {T(j, 4)} := by {pre}cr
    rw [e]; exact t{4 * j + 4}''')
    for i in range(6):
        j = bj[i]
        A(f'''  · have e : cr2 ({XN[i]} - {VN[i]}) ({VN[(i + 1) % 6]} - {VN[i]}) = {T(j, 4)} := by {pre}cr
    rw [e]; exact t{4 * j + 4}''')
    A(f'''
/-! ## The tiling -/

theorem {pre}_open (hH : 0 < H) (hc : CP6 {' '.join(VN)}) :
    ∀ z ∈ {pre}U {PA} H, ∃ ε > 0, Metric.ball z ε ⊆ {pre}U {PA} H :=
  hex_open hH (fun k => ⇑({fam['cell']} k)) ({fam['lat']})
    (fun k => ⟨({fam['cell']} k).symm, {fam['cont']}, ({fam['cell']} k).apply_symm_apply,
      ({fam['cell']} k).symm_apply_apply⟩)
    ({pre}_star hH hc) (fun k x _ hv => {pre}U_inv k x hv)

theorem {pre}_fan_pos (hc : CP6 {' '.join(VN)}) : (0 : ℝ) < {fam['fan']} := by
  obtain ⟨{ALLT}⟩ := hc
  have e2 : cr2 ({VN[2]} - {VN[0]}) ({VN[3]} - {VN[0]}) = {T(2, 3)} := by {pre}cr
  have e3 : cr2 ({VN[3]} - {VN[0]}) ({VN[4]} - {VN[0]}) = {T(3, 2)} := by {pre}cr
  have e4 : cr2 ({VN[4]} - {VN[0]}) ({VN[5]} - {VN[0]}) = {T(4, 1)} := by {pre}cr
  have := @{pre}_fan {PA}
  linarith
''')
    A(fam['tail'].replace('@PR@', PR).replace('@SET@', SET).replace('@CP@', f"CP6 {' '.join(VN)}").replace('@V0@', VN[0]).replace('@PA@', PA))
    open(f'{out}/{fam["file"]}', 'w').write('\n'.join(L))
    print('written', fam['file'], sum(x.count('\n') + 1 for x in L), 'lines; preimages', pre_v, 'corner quantities', aj, bj)

# ------------------------------------------------------------------ the second family (pgg)
E1 = [1, 1, -1, -1]; E2 = [1, -1, -1, 1]; C1 = [0, 1, 0, 1]; C2 = [0, 0, 1, -1]
def pm2(e, k, x0, x1, v):
    return (E1[k] * v[0] + C1[k] * e['p'] + 2 * e['p'] * x0, E2[k] * v[1] + C2[k] * e['q'] + 2 * e['q'] * x1)
def prod2(k, k2):
    s = (E1[k] * E1[k2], E2[k] * E2[k2])
    return [(1, 1), (1, -1), (-1, -1), (-1, 1)].index(s)
def shift2(k, k2):
    kk = prod2(k, k2)
    d1 = Fr(E1[k] * C1[k2] + C1[k] - C1[kk], 2); d2 = Fr(E2[k] * C2[k2] + C2[k] - C2[kk], 2)
    assert d1.denominator == 1 and d2.denominator == 1
    return kk, int(d1), int(d2)
def term(i, s, d):
    t = f"x {i} {'+' if s == 1 else '-'} x' {i}"
    if d: t += f" {'+' if d > 0 else '-'} {abs(d)}"
    return t
def compose2(k, k2):
    kk, d1, d2 = shift2(k, k2)
    return kk, (term(0, E1[k], d1), term(1, E2[k], d2))
def compose2n(k, k2, x, x2):
    kk, d1, d2 = shift2(k, k2)
    return (x[0] + E1[k] * x2[0] + d1, x[1] + E2[k] * x2[1] + d2)

fam2 = dict(pre='h2', file='P4Hex2Fam.lean', params=['a1', 'a2', 'b1', 'b2', 'p', 'q'], NM=4, ptsdef='Octahedra.hex2Pts',
    pts=['(a1, a2)', '(b1, b2)', '(-b1, -q - b2)', '(a1 + p, -a2)', '(b1 + p, -b2)', '(-a1, q - a2)'],
    Xs=['-b1 - p, q + b2', '-a1 - p, a2 - q', '-a1, -q - a2', 'p - a1, a2 - q', 'p - b1, q + b2', '-b1, q - b2'],
    tiles=[(1, -1, 0), (2, 0, -1), (3, 0, 0), (1, 0, 0), (3, 0, 1), (2, 0, 0)], pm=pm2,
    compose=compose2, compose_num=compose2n, fan='2 * (p * q)', fan_num=lambda e: 2 * e['p'] * e['q'],
    lat='h2b p q H', cell='h2cell p q', map='h2map p q', simps='h2e1, h2e2, h2c1, h2c2',
    cont='(h2cell p q k).symm.continuous',
    head='''module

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
''',
    defs=f'''def h2e1 : Fin 4 → ℝ := ![1, 1, -1, -1]
def h2e2 : Fin 4 → ℝ := ![1, -1, -1, 1]
def h2c1 (p : ℝ) : Fin 4 → ℝ := ![0, p, 0, p]
def h2c2 (q : ℝ) : Fin 4 → ℝ := ![0, 0, q, -q]

/-- the plane motions: `id`, the glide reflection, the half-turn and their product (`k = 0 … 3`), followed by the
lattice translation `(2 p x₀, 2 q x₁)` -/
def h2map (p q : ℝ) (k : Fin 4) (x0 x1 : ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (h2e1 k * v.1 + h2c1 p k + 2 * p * x0, h2e2 k * v.2 + h2c2 q k + 2 * q * x1)

/-- the four motions of space over them (the height kept) -/
noncomputable def h2cell (p q : ℝ) : Fin 4 → Space ≃ᵃⁱ[ℝ] Space :=
  ![isoR ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] {ORTH} !₂[0, 0, 0],
    isoR ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] {ORTH} !₂[p, 0, 0],
    isoR ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]] {ORTH} !₂[0, q, 0],
    isoR ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]] {ORTH} !₂[p, -q, 0]]

/-- the lattice -/
noncomputable def h2b (p q H : ℝ) : Fin 3 → Space := ![!₂[2 * p, 0, 0], !₂[0, 2 * q, 0], !₂[0, 0, H]]
''',
    applies='''theorem h2cell_apply (k : Fin 4) (v : Space) :
    h2cell p q k v = !₂[h2e1 k * v 0 + h2c1 p k, h2e2 k * v 1 + h2c2 q k, v 2] := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [h2cell, isoR_coord, h2e1, h2e2, h2c1, h2c2] <;> ring

theorem h2lat (x : Fin 3 → ℤ) : latR (h2b p q H) x = !₂[2 * p * (x 0 : ℝ), 2 * q * x 1, H * x 2] := by
  ext i; fin_cases i <;> simp [latR, h2b, Fin.sum_univ_three] <;> ring''',
    tail='''theorem h2_rdet : rdet (h2b p q H 0) (h2b p q H 1) (h2b p q H 2) = 4 * (p * q) * H := by
  simp [rdet, h2b]; ring

theorem h2_vol (hH : 0 < H) (hc : @CP@) :
    ∑ k, volume (h2cell p q k '' @PR@) ≤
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
theorem h2_fillsSpace (hH : 0 < H) (hc : @CP@) : FillsSpace (@PR@) := by
  have hpq : (0 : ℝ) < p * q := by linarith [h2_fan_pos hc]
  have hb : rdet (h2b p q H 0) (h2b p q H 1) (h2b p q H 2) ≠ 0 := by
    rw [h2_rdet]; exact (mul_pos (mul_pos (by norm_num) hpq) hH).ne'
  have hS : @SET@.Finite := by simp
  have hfin : (liftP 0 '' @SET@ ∪ liftP H '' @SET@).Finite := (hS.image _).union (hS.image _)
  exact ⟨_, _, tiling_of_local_cover (b := h2b p q H) hb (hfin.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    ⟨_, subset_convexHull ℝ _ (Or.inl (mem_image_of_mem _ (by simp : @V0@ ∈ @SET@)))⟩ (h2cell p q)
    (h2_open hH hc) (h2_vol hH hc)⟩

end H2

/-- **8-II, every member**: the right prism of every height over every strictly convex hexagon of the second family
fills space -/
theorem goldberg8IIfam_fillsSpace (a1 a2 b1 b2 p q H : ℝ) (hH : 0 < H)
    (hc : Octahedra.ConvexPos6 (Octahedra.hex2Pts a1 a2 b1 b2 p q)) :
    FillsSpace (Octahedra.hexPrism (Octahedra.hex2Pts a1 a2 b1 b2 p q) H) :=
  h2_fillsSpace hH (cp6_of_pos _ hc)

/-- **the hypotheses are met**: a member -/
example : FillsSpace (Octahedra.hexPrism (Octahedra.hex2Pts 0 2 (-2) 1 3 4) 1) :=
  goldberg8IIfam_fillsSpace _ _ _ _ _ _ _ one_pos (by
    intro i j h1 h2
    fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (simp [Octahedra.hex2Pts]; norm_num))

end GoldbergRevisited
''')

# ------------------------------------------------------------------ the third family (p3), in the triangular frame
M3 = [((1, 0), (0, 1)), ((-1, -1), (1, 0)), ((0, 1), (-1, -1))]
def rot3(k, v): return (M3[k][0][0] * v[0] + M3[k][0][1] * v[1], M3[k][1][0] * v[0] + M3[k][1][1] * v[1])
def pm3(e, k, x0, x1, v):
    r = rot3(k, v)
    return (r[0] + 2 * x0 + x1, r[1] - x0 + x1)
RL = [lambda a, b: (a, b), lambda a, b: (-a - b, a), lambda a, b: (b, -a - b)]      # the turn on lattice coordinates
RLS = [("x' 0", "x' 1"), ("- x' 0 - x' 1", "x' 0"), ("x' 1", "- x' 0 - x' 1")]
def compose3(k, k2):
    a, b = RLS[k]
    f = lambda i, s: f'x {i} {s}' if s.startswith('-') else f'x {i} + {s}'
    return (k + k2) % 3, (f(0, a), f(1, b))
def compose3n(k, k2, x, x2):
    r = RL[k](x2[0], x2[1])
    return (x[0] + r[0], x[1] + r[1])
# check that the turn acts on the lattice coordinates as RL
for k in range(3):
    for x in [(1, 0), (0, 1), (2, -3)]:
        v = (2 * x[0] + x[1], -x[0] + x[1]); r = rot3(k, v); y = RL[k](*x)
        assert r == (2 * y[0] + y[1], -y[0] + y[1])

fam3 = dict(pre='h3', file='P4Hex3Fam.lean', params=['a1', 'a2'], NM=3, ptsdef='Octahedra.hex3Pts',
    pts=['(a1, a2)', '(0, 0)', '(a2, -a1 - a2)', '(1, 0)', '(1 - a1 - a2, a1 + 1)', '(0, 1)'],
    Xs=['-1, 1', '-a1 - a2, a1', '1, -1', 'a1 + 2, a2 - 1', '1, 1', 'a2 - 1, 2 - a1 - a2'],
    tiles=[(1, 0, 0), (2, 0, 0), (1, 1, 0), (2, 0, 1), (1, 0, 1), (2, -1, 1)], pm=pm3,
    compose=compose3, compose_num=compose3n, fan='2', fan_num=lambda e: 2,
    lat='h3b H', cell='h3Fam', map='h3map', simps='h3m11, h3m12, h3m21, h3m22',
    cont='(h3Fam k).symm.continuous_of_finiteDimensional',
    head='''module

public import GoldbergRevisited.P4HexChart
public import GoldbergRevisited.P4Images

@[expose] public section

/-!
# Goldberg's 8-III (the right prisms over the hexagons of the third family): every member fills space

A hexagon `A B C D E F` of the third family has `B = D = F = 2π/3`, `AB = BC`, `CD = DE` and `EF = FA` (Reinhardt's
type 3). Its plane tiling has the group p3: the turns by a third about `B`, `D` and `F`, and three tiles meet at every
corner.

**Normal form.** `B`, `D`, `F` are the corners of an equilateral triangle. In the triangular frame
`(u, v) ↦ (u + v/2, √3/2 · v)` they are `(0, 0)`, `(1, 0)`, `(0, 1)`, the turn by a third about the origin is
`R (u, v) = (-u - v, u)`, and with `A = (a₁, a₂)`: `C = R² A = (a₂, -a₁ - a₂)` and
`E = D + R² (C - D) = (1 - a₁ - a₂, a₁ + 1)`: two parameters, as the type up to similarity. The motions of a cell are
`id, R, R²`; the lattice is `(2, -1), (1, 1)` in the frame, the cell holds three hexagons and the hexagon's area is
that of the rhombus on `B D`, `B F`.

**Proof.** In the frame, where every coordinate is rational in the parameters: the copies cover a ball round each of
their points (`hex_open`, from the star of the base tile, `h3_star`), and their volumes add up to the covolume
(`prism6_volume_le`); `tiling_of_frame_open` carries the tiling to Euclidean coordinates, where the motions are
isometries. The motions are turns about the axis of the prism and translations, so they commute with every
`diag(a, a, c)`: every such image fills space (`h3_image`), which gives every size and every height. The only
hypothesis is that the hexagon is strictly convex. The file is written by `scripts/gen_hexfam.py`, which checks each
identity at random rational parameters before writing it; Lean checks it for all parameters. With Claude (Anthropic).
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

section H3
''',
    defs='''def h3m11 : Fin 3 → ℝ := ![1, -1, 0]
def h3m12 : Fin 3 → ℝ := ![0, -1, 1]
def h3m21 : Fin 3 → ℝ := ![0, 1, -1]
def h3m22 : Fin 3 → ℝ := ![1, 0, -1]

/-- the plane motions in the frame: `id, R, R²` (`k = 0, 1, 2`) followed by the lattice translation
`x₀ (2, -1) + x₁ (1, 1)` -/
def h3map (k : Fin 3) (x0 x1 : ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (h3m11 k * v.1 + h3m12 k * v.2 + 2 * x0 + x1, h3m21 k * v.1 + h3m22 k * v.2 - x0 + x1)

noncomputable def h3M0 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
noncomputable def h3M1 : Fin 3 → Fin 3 → ℝ := ![![(-1), (-1), 0], ![1, 0, 0], ![0, 0, 1]]
noncomputable def h3M2 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![(-1), (-1), 0], ![0, 0, 1]]

theorem h3M0_h (z : Space) : matL h3M0 (matL h3M0 z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, h3M0]

theorem h3M12_h (z : Space) : matL h3M1 (matL h3M2 z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, h3M1, h3M2] <;> ring

theorem h3M21_h (z : Space) : matL h3M2 (matL h3M1 z) = z := by
  ext i; fin_cases i <;> simp [matL_apply, h3M1, h3M2] <;> ring

/-- the three motions of space in the frame (the height kept) -/
noncomputable def h3Fam : Fin 3 → Space ≃ᵃ[ℝ] Space :=
  ![affR h3M0 h3M0 h3M0_h h3M0_h !₂[0, 0, 0], affR h3M1 h3M2 h3M12_h h3M21_h !₂[0, 0, 0],
    affR h3M2 h3M1 h3M21_h h3M12_h !₂[0, 0, 0]]

noncomputable def h3RM0 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
noncomputable def h3RM1 : Fin 3 → Fin 3 → ℝ := ![![(-1/2), ((-1/2) * √3), 0], ![((1/2) * √3), (-1/2), 0], ![0, 0, 1]]
noncomputable def h3RM2 : Fin 3 → Fin 3 → ℝ := ![![(-1/2), ((1/2) * √3), 0], ![((-1/2) * √3), (-1/2), 0], ![0, 0, 1]]

theorem h3RM0_ortho : OrthoR h3RM0 := by unfold OrthoR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h3RM0]

theorem h3RM1_ortho : OrthoR h3RM1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [OrthoR, h3RM1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (norm_num; done) | ring1 | linear_combination (1/4 : ℝ) * h3 | nlinarith [h3]

theorem h3RM2_ortho : OrthoR h3RM2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [OrthoR, h3RM2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (norm_num; done) | ring1 | linear_combination (1/4 : ℝ) * h3 | nlinarith [h3]

noncomputable def h3R0 : Space ≃ᵃⁱ[ℝ] Space := isoR h3RM0 h3RM0_ortho !₂[0, 0, 0]
noncomputable def h3R1 : Space ≃ᵃⁱ[ℝ] Space := isoR h3RM1 h3RM1_ortho !₂[0, 0, 0]
noncomputable def h3R2 : Space ≃ᵃⁱ[ℝ] Space := isoR h3RM2 h3RM2_ortho !₂[0, 0, 0]

/-- the three motions of space in Euclidean coordinates: the turns by thirds about the axis -/
noncomputable def h3RFam : Fin 3 → Space ≃ᵃⁱ[ℝ] Space := ![h3R0, h3R1, h3R2]

/-- the lattice in the frame -/
noncomputable def h3b (H : ℝ) : Fin 3 → Space := ![!₂[2, -1, 0], !₂[1, 1, 0], !₂[0, 0, H]]
''',
    applies='''theorem h3cell_apply (k : Fin 3) (v : Space) :
    h3Fam k v = !₂[h3m11 k * v 0 + h3m12 k * v 1, h3m21 k * v 0 + h3m22 k * v 1, v 2] := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [h3Fam, affR_coord, h3M0, h3M1, h3M2, h3m11, h3m12, h3m21, h3m22] <;> ring

theorem h3Fam_vol (k : Fin 3) (S : Set Space) : volume (h3Fam k '' S) = volume S := by
  fin_cases k
  · exact volume_affR_image h3M0 h3M0 h3M0_h h3M0_h _ (by simp [h3M0, rdet] <;> norm_num) S
  · exact volume_affR_image h3M1 h3M2 h3M12_h h3M21_h _ (by simp [h3M1, rdet] <;> norm_num) S
  · exact volume_affR_image h3M2 h3M1 h3M21_h h3M12_h _ (by simp [h3M2, rdet] <;> norm_num) S

theorem h3lat (x : Fin 3 → ℤ) : latR (h3b H) x = !₂[2 * (x 0 : ℝ) + x 1, -(x 0 : ℝ) + x 1, H * x 2] := by
  ext i; fin_cases i <;> simp [latR, h3b, Fin.sum_univ_three] <;> ring''',
    tail='''theorem h3_rdet : rdet (h3b H 0) (h3b H 1) (h3b H 2) = 3 * H := by
  simp [rdet, h3b]; ring

theorem h3_vol (hH : 0 < H) (hc : @CP@) :
    ∑ k, volume (h3Fam k '' @PR@) ≤
      ENNReal.ofReal |rdet (h3b H 0) (h3b H 1) (h3b H 2)| := by
  have hv := prism6_volume_le hc hH
  rw [h3_fan] at hv
  simp only [Fin.sum_univ_three, h3Fam_vol]
  rw [h3_rdet, abs_of_pos (by positivity)]
  calc _ ≤ ENNReal.ofReal (2 * H / 2) + ENNReal.ofReal (2 * H / 2) + ENNReal.ofReal (2 * H / 2) := by gcongr
    _ = ENNReal.ofReal (3 * H) := by
        have h0 : (0 : ℝ) ≤ 2 * H / 2 := by positivity
        rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) h0]
        congr 1; ring

/-- the tiling in Euclidean coordinates -/
theorem h3_isTiling (hH : 0 < H) (hc : @CP@) :
    IsTiling (hexF '' @PR@) (fun ix : Fin 3 × (Fin 3 → ℤ) =>
      (h3RFam ix.1).trans (AffineIsometryEquiv.constVAdd ℝ Space (latR (fun i => hexF (h3b H i)) ix.2))) := by
  have hb : rdet (h3b H 0) (h3b H 1) (h3b H 2) ≠ 0 := by rw [h3_rdet]; positivity
  have hS : @SET@.Finite := by simp
  have hfin : (liftP 0 '' @SET@ ∪ liftP H '' @SET@).Finite := (hS.image _).union (hS.image _)
  refine tiling_of_frame_open hexF hb (hfin.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _)
    ⟨_, subset_convexHull ℝ _ (Or.inl (mem_image_of_mem _ (by simp : @V0@ ∈ @SET@)))⟩ h3Fam h3RFam ?_
    (h3_open hH hc) (h3_vol hH hc)
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro k z
  fin_cases k <;> (ext i; fin_cases i <;> simp [isoR_coord, hexF_apply, h3RFam, h3R0, h3R1, h3R2, h3RM0, h3RM1, h3RM2, h3cell_apply, h3m11, h3m12, h3m21, h3m22] <;> ring_nf <;> (try simp only [h3']) <;> (try ring))

/-- **every image under `diag(a, a, c)` of the prism of height `H` over every strictly convex hexagon of the third
family fills space** -/
theorem h3_image (hH : 0 < H) (hc : @CP@) {a c : ℝ} (ha : a ≠ 0) (hc' : c ≠ 0) :
    FillsSpace (dE ha hc' '' (hexF '' @PR@)) := by
  refine fillsSpace_image_of_conj h3RFam ![isoR h3RM0 h3RM0_ortho (dE ha hc' (h3R0 0)), isoR h3RM1 h3RM1_ortho (dE ha hc' (h3R1 0)), isoR h3RM2 h3RM2_ortho (dE ha hc' (h3R2 0))]
    (fun i => hexF (h3b H i)) (dE ha hc') (h3_isTiling hH hc) ?_
  intro j z
  fin_cases j
  · exact isoR_conj _ h3RM0 h3RM0_ortho _ z (fun w => by ext i; fin_cases i <;> simp [matL_apply, h3RM0, dE_apply])
  · exact isoR_conj _ h3RM1 h3RM1_ortho _ z (fun w => by ext i; fin_cases i <;> simp [matL_apply, h3RM1, dE_apply] <;> ring)
  · exact isoR_conj _ h3RM2 h3RM2_ortho _ z (fun w => by ext i; fin_cases i <;> simp [matL_apply, h3RM2, dE_apply] <;> ring)

end H3

/-- **8-III, every member**: every image under `diag(a, a, c)` of the right prism over every strictly convex hexagon
of the third family fills space (every size and every height) -/
theorem goldberg8IIIfam_image (a1 a2 : ℝ) (hc : Octahedra.ConvexPos6 (Octahedra.hex3Pts a1 a2)) {a c : ℝ} (ha : a ≠ 0)
    (hc' : c ≠ 0) : FillsSpace (dE ha hc' '' (hexF '' Octahedra.hexPrism (Octahedra.hex3Pts a1 a2) 1)) :=
  h3_image one_pos (cp6_of_pos _ hc) ha hc'

/-- **the hypotheses are met**: a member -/
example : FillsSpace (dE (one_ne_zero (α := ℝ)) (one_ne_zero (α := ℝ)) '' (hexF '' Octahedra.hexPrism (Octahedra.hex3Pts (-1/2) (3/4)) 1)) :=
  goldberg8IIIfam_image _ _ (by
    intro i j h1 h2
    fin_cases i <;> fin_cases j <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | (simp [Octahedra.hex3Pts] <;> norm_num)) _ _

end GoldbergRevisited
''')

def convex(Pv): return all(cr(sub(Pv[(i + 1) % 6], Pv[i]), sub(Pv[j], Pv[i])) > 0 for i in range(6) for j in range(6) if j != i and j != (i + 1) % 6)
def member(fam, cands):
    for c in cands:
        e = dict(zip(fam['params'], c))
        if convex([tuple(Fr(x) for x in eval(s, {}, e)) for s in fam['pts']]): return c
    raise SystemExit('no member')
import itertools
m2 = member(fam2, [c for c in itertools.product(range(-3, 4), repeat=4) for c in [c + (3, 4)]])
m3 = member(fam3, [(Fr(-1, 3), Fr(2, 3)), (Fr(-1, 2), Fr(3, 4))])
lean = lambda x: f'({x})' if (x < 0 or Fr(x).denominator != 1) else str(x)
fam2['tail'] = fam2['tail'].replace('Octahedra.hex2Pts 0 2 (-2) 1 3 4', 'Octahedra.hex2Pts ' + ' '.join(lean(x) for x in m2))
fam3['tail'] = fam3['tail'].replace('Octahedra.hex3Pts (-1/2) (3/4)', 'Octahedra.hex3Pts ' + ' '.join(lean(x) for x in m3))
print('members', m2, m3)
for fam in (fam2, fam3): build(fam)
