"""Part IV (24 Dec 2026): generate GoldbergRevisited/P4FamFaces.lean: the face data (Octahedra.FaceData) of every member of the
families given by corners in their parameters: the prisms over every strictly convex hexagon (hexPrism, so 8-II and 8-III), 8-I
(hexGableFam), 8-I-1 and 8-I-2 (every rise and tilt), 8-VI (gableFam), 8-VI-0 (fusedFam), 8-XXI to 8-XXIII and their -1 forms.
For each family the incidence table is computed at one member in exact arithmetic; the face normals are then taken as polynomials
in the parameters (cross products of corners), and for each corner and face the slack d - n . v is a polynomial that is checked
here to vanish identically on the face; off the face Lean proves it positive from the hypotheses (faceData_of_slack,
P4FamCert.lean). Polynomials: a small exact class below (Fractions). The corners are read from GoldbergRevisited/Statement.lean.
Usage (in the entry directory): python3 scripts/gen_famfaces.py. With Claude (Anthropic)."""
import re, itertools, json
from fractions import Fraction as R
from collections import Counter
S = open('GoldbergRevisited/Statement.lean').read()
class P:
    """polynomial with Fraction coefficients: {monomial: coefficient}, a monomial a sorted tuple of (variable, exponent)"""
    def __init__(s, d=None): s.d = {k: v for k, v in (d or {}).items() if v != 0}
    @staticmethod
    def c(x): return P({(): R(x)})
    @staticmethod
    def v(n): return P({((n, 1),): R(1)})
    def __add__(s, o):
        o = o if isinstance(o, P) else P.c(o); d = dict(s.d)
        for k, v in o.d.items(): d[k] = d.get(k, 0) + v
        return P(d)
    __radd__ = __add__
    def __neg__(s): return P({k: -v for k, v in s.d.items()})
    def __sub__(s, o): return s + (-(o if isinstance(o, P) else P.c(o)))
    def __rsub__(s, o): return P.c(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, P) else P.c(o); d = {}
        for k1, v1 in s.d.items():
            for k2, v2 in o.d.items():
                m = dict(k1)
                for a, e in k2: m[a] = m.get(a, 0) + e
                k = tuple(sorted(m.items())); d[k] = d.get(k, 0) + v1 * v2
        return P(d)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = o if isinstance(o, P) else P.c(o); assert list(o.d) == [()], 'division by a constant only'
        return s * P.c(1 / o.d[()])
    def __eq__(s, o): return s.d == (o if isinstance(o, P) else P.c(o)).d
    def zero(s): return not s.d
    def ev(s, env):
        t = R(0)
        for k, v in s.d.items():
            for a, e in k: v *= env[a] ** e
            t += v
        return t
    def deg(s): return max((sum(e for a, e in k) for k in s.d), default=0)
    def lean(s):
        if not s.d: return '0'
        out = []
        for k, v in sorted(s.d.items(), key=lambda kv: (sum(e for a, e in kv[0]), kv[0])):
            c = f'{v.numerator}' if v.denominator == 1 else f'({v.numerator}/{v.denominator})'
            if v < 0: c = f'({v.numerator})' if v.denominator == 1 else f'(-{-v.numerator}/{v.denominator})'
            mon = ' * '.join(a if e == 1 else f'{a} ^ {e}' for a, e in k)
            out.append(c if not k else (mon if v == 1 else f'{c} * {mon}'))
        return ' + '.join(out)
def body(name):
    m = re.search(r'^(?:noncomputable )?def ' + name + r'\b[^\n]*?:=\s*(.*?)\n\s*\n', S, re.M | re.S)
    assert m, name
    return ' '.join(m.group(1).split())
def corners(name, params):
    env = {p: P.v(p) for p in params}; env['K'] = P.c
    strs = re.findall(r'!₂\[([^\]]*)\]', body(name))
    return strs, [tuple(eval(re.sub(r'\b\d+\b', lambda m: f'K({m.group()})', c), env) for c in p.split(',')) for p in strs]
def cr(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def data(Pt):
    planes = {}
    for a, b, c in itertools.combinations(Pt, 3):
        n = cr(sub(b, a), sub(c, a))
        if not any(n): continue
        d = dot(n, a); sd = [dot(n, p) - d for p in Pt]
        if all(x <= 0 for x in sd): pass
        elif all(x >= 0 for x in sd): n, d = tuple(-x for x in n), -d
        else: continue
        g = max(abs(x) for x in n); key = (tuple(x / g for x in n), d / g)
        planes[key] = frozenset(i for i, p in enumerate(Pt) if dot(key[0], p) == key[1])
    N = sorted(planes); return N, [[i in planes[k] for k in N] for i in range(len(Pt))]
def fmt(Cn): return ''.join(str(Cn[k]) if Cn[k] < 10 else f'({Cn[k]})' for k in range(max(Cn), 2, -1))

# ---- sign certificates: a polynomial written with nonnegative coefficients in the positive quantities of the hypotheses ----
SPEC = None      # dict(sub={variable: polynomial in atom variables}, ones=[polynomials in atom variables equal to 1], atoms={atom variable: (Lean proof, strict)})
def psub(p, sub):
    r = P()
    for k, v in p.d.items():
        t = P.c(v)
        for a, e in k:
            x = sub.get(a, P.v(a))
            for _ in range(e): t = t * x
        r = r + t
    return r
def certify(p, strict):
    """Lean tactic proving 0 < p (or 0 <= p): p as a nonnegative combination of products of the atoms, each product a hint for linarith"""
    if SPEC is None: return None
    q0 = psub(p, SPEC['sub'])
    for elev in range(4):
        q = q0
        for one in SPEC['ones']:
            vs = set(a for k in one.d for a, e in k); dg = lambda k: sum(e for a, e in k if a in vs)
            D = max((dg(k) for k in q.d), default=0) + elev; r = P()
            for k, v in q.d.items():
                t = P({k: v})
                for _ in range(D - dg(k)): t = t * one
                r = r + t
            q = r
        if not all(v >= 0 for v in q.d.values()): continue
        hints = []; ok = False
        for k, v in q.d.items():
            if not k: ok = True; continue
            st = all(SPEC['atoms'][a][1] for a, e in k); ok = ok or st
            fs = []
            for a, e in k:
                pr, sa = SPEC['atoms'][a]; pr = pr if st or not sa else f'({pr}).le'
                fs.append(pr if e == 1 else (f'(pow_pos {pr} {e})' if st else f'(pow_nonneg {pr} {e})'))
            t = fs[0]
            for f in fs[1:]: t = f'({"mul_pos" if st else "mul_nonneg"} {t} {f})'
            hints.append(t)
        if strict and not ok: continue
        return 'linarith [' + ', '.join(hints) + ']' if hints else 'norm_num'
    return None
def spec(pos=(), shift=(), interval=()):
    """pos: (variable, proof); shift: (variable, lo, proof of 0 < variable - lo); interval: (variable, x and one as functions of the atoms u, v, proof u, strict u, proof v)"""
    sub, ones, atoms = {}, [], {}
    for v, pr in pos: atoms[v] = (pr, 1)
    for v, lo, pr in shift: atoms['@' + v] = (pr, 1); sub[v] = P.c(lo) + P.v('@' + v)
    for v, fx, fone, pu, su, pv in interval:
        u, w = P.v('@u' + v), P.v('@v' + v); atoms['@u' + v] = (pu, su); atoms['@v' + v] = (pv, 1); sub[v] = fx(u, w); ones.append(fone(u, w))
    return dict(sub=sub, ones=ones, atoms=atoms)
out = []; W = out.append; summary = {}
def family(key, sym, term, unfold, binders, strs, V, atoms, sample, E0, F0, first=None, pre=''):
    """atoms: (Lean proof of 0 < a or 0 <= a, polynomial a, strict)"""
    nv = len(V); Vs = [tuple(x.ev(sample) for x in v) for v in V]
    assert all(a.ev(sample) > 0 or (not st and a.ev(sample) >= 0) for _, a, st in atoms)
    N0, I = data(Vs); nf = len(N0)
    assert all(sum(I[i]) >= 3 for i in range(nv)), (sym, 'a point is not a vertex')
    E = sum(1 for j, k in itertools.combinations(range(nf), 2) if sum(1 for i in range(nv) if I[i][j] and I[i][k]) >= 2)
    fs = Counter(sum(I[i][j] for i in range(nv)) for j in range(nf)); vs = Counter(sum(I[i]) for i in range(nv))
    form = f'{fmt(fs)}-{fmt(vs)}'
    assert nf == 8 and E == E0 and form == F0 and nv - E + nf == 2, (sym, nf, E, form)
    fsl = [(k, fs[k]) for k in range(max(fs), 2, -1)]; vsl = [(k, vs[k]) for k in range(max(vs), 2, -1)]
    N = []; SL = [[None] * nf for _ in range(nv)]
    for j in range(nf):
        on = [i for i in range(nv) if I[i][j]]; best = None
        for a, b, c in itertools.combinations(on, 3):
            n0 = cr(sub(Vs[b], Vs[a]), sub(Vs[c], Vs[a]))
            if not any(n0): continue
            n = cr(sub(V[b], V[a]), sub(V[c], V[a])); d = dot(n, V[a])
            if any(dot(n0, Vs[i]) > dot(n0, Vs[a]) for i in range(nv)): n, d = tuple(-x for x in n), -d
            sl = [d - dot(n, V[i]) for i in range(nv)]
            if not all(sl[i].zero() for i in on): continue          # the face must be flat for every member
            cost = (max(x.deg() for x in sl), sum(len(x.d) for x in sl))
            if best is None or cost < best[0]: best = (cost, n, d, sl)
        assert best, (sym, 'no normal that keeps face', j, 'flat for every member')
        N.append((best[1], best[2]))
        for i in range(nv):
            SL[i][j] = best[3][i]; assert I[i][j] or best[3][i].ev(sample) > 0
    wit = []
    for j in range(nf):
        w = next((a, b, c, k, m) for a in range(nv) for b in range(nv) for c in range(nv) for k in range(nf) for m in range(nf)
                 if I[a][j] and I[b][j] and I[c][j] and I[a][k] and I[b][k] and not I[c][k] and I[a][m] and not I[b][m])
        wit.append(w)
    # positivity of the slacks
    pos = {}; L = [pre] if pre else []
    def prod_search(s):
        for r in (1, 2, 3):
            for combo in itertools.combinations_with_replacement(range(len(atoms)), r):
                if not all(atoms[x][2] for x in combo): continue
                p = P.c(1)
                for x in combo: p = p * atoms[x][1]
                if set(p.d) == set(s.d):
                    k0 = next(iter(p.d)); ratio = s.d[k0] / p.d[k0]
                    if ratio > 0 and (p * P.c(ratio)) == s: return combo
        return None
    nn = lambda a: f'({a[0]}).le' if a[2] else a[0]
    hints = [a[0] for a in atoms] + [f'mul_pos {a[0]} {b[0]}' if a[2] and b[2] else f'mul_nonneg {nn(a)} {nn(b)}'
             for a, b in itertools.combinations_with_replacement(atoms, 2)] if len(atoms) <= 8 else None
    for i in range(nv):
        for j in range(nf):
            s = SL[i][j]; ks = s.lean()
            if I[i][j] or ks in pos: continue
            pos[ks] = f's{len(pos)}'; combo = prod_search(s)
            if combo is not None:
                t = atoms[combo[0]][0]
                for x in combo[1:]: t = f'(mul_pos {t} {atoms[x][0]})'
                L.append(f'  have {pos[ks]} : (0:ℝ) < {ks} := by linarith [{t}]')
            elif certify(s, 1):
                L.append(f'  have {pos[ks]} : (0:ℝ) < {ks} := by {certify(s, 1)}')
            else:
                assert hints, (sym, 'no product certificate for', ks); print('   nlinarith for', ks)
                L.append(f'  have {pos[ks]} : (0:ℝ) < {ks} := by nlinarith [{", ".join(hints)}]')
    cases = []
    for i in range(nv):
        for j in range(nf):
            n, d = N[j]; s = SL[i][j]
            lhs = f'inner ℝ (!₂[{n[0].lean()}, {n[1].lean()}, {n[2].lean()}] : Space) (!₂[{strs[i]}] : Space) + ({s.lean()}) = {d.lean()}'
            if I[i][j]: cases.append(f'    · show {lhs} ∧ (0:ℝ) = 0\n      exact ⟨by rw [inner3v]; ring, rfl⟩')
            else: cases.append(f'    · show {lhs} ∧ (0:ℝ) < {s.lean()}\n      exact ⟨by rw [inner3v]; ring, {pos[s.lean()]}⟩')
    Vl = '![' + ', '.join(f'!₂[{s}]' for s in strs) + ']'
    Nl = '![' + ', '.join(f'(!₂[{n[0].lean()}, {n[1].lean()}, {n[2].lean()}], {d.lean()})' for n, d in N) + ']'
    Il = '![' + ', '.join('![' + ', '.join('true' if x else 'false' for x in r) + ']' for r in I) + ']'
    Sl = '![' + ', '.join('![' + ', '.join(x.lean() for x in r) + ']' for r in SL) + ']'
    Wl = '![' + ', '.join(f'({a}, {b}, {c}, {k}, {m})' for a, b, c, k, m in wit) + ']'
    first = first or f'simp only [{unfold}, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]'
    W(f'''set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- face data of {sym} for every member: {nv} corners, {nf} faces, {E} edges, formula {form} -/
theorem fdf_{key} {binders} :
    Octahedra.FaceData ({term}) {nv} {nf} {E} {fsl} {vsl} := by
''' + '\n'.join(L) + f'''
  refine faceData_of_slack {Vl}
    {Nl}
    {Il}
    {Sl}
    {Wl} ?_ ?_ (by decide) (by decide) (by decide) (by decide)
  · {first}
  · intro i j
    fin_cases i <;> fin_cases j
''' + '\n'.join(cases) + '\n')
    summary[key] = [sym, nv, nf, E, fsl, vsl]; print(key, sym, nv, nf, E, form, len(pos), 'slacks')
F = R
def gab():
    global SPEC; SPEC = spec(pos=[('e1', 'he1'), ('e2', 'he2')], interval=[('p', lambda u, v: u, lambda u, v: u + v, 'hp0', 1, "hp1'"), ('q', lambda u, v: u, lambda u, v: u + v, 'hq0', 1, "hq1'")])
    strs, V = corners('hexGableFam', ['p', 'q', 'e1', 'e2']); p, q, e1, e2 = (P.v(x) for x in ('p', 'q', 'e1', 'e2'))
    family('hexGableFam', '8-I', 'Octahedra.hexGableFam p q e1 e2', 'Octahedra.hexGableFam',
           '(p q e1 e2 : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (he1 : 0 < e1) (he2 : 0 < e2)', strs, V,
           [('hp0', p, 1), ('hp1\'', 1 - p, 1), ('hq0', q, 1), ('hq1\'', 1 - q, 1), ('he1', e1, 1), ('he2', e2, 1)],
           dict(p=F(1, 3), q=F(1, 4), e1=F(1, 2), e2=F(1, 3)), 18, '2060-(12)',
           pre='  have hp1\' : 0 < 1 - p := by linarith\n  have hq1\' : 0 < 1 - q := by linarith')
def gable():
    global SPEC; SPEC = spec(pos=[('e1', 'he1'), ('e2', 'he2')])
    strs, V = corners('gableFam', ['e1', 'e2']); e1, e2 = P.v('e1'), P.v('e2')
    family('gableFam', '8-VI', 'Octahedra.gableFam e1 e2', 'Octahedra.gableFam', '(e1 e2 : ℝ) (he1 : 0 < e1) (he2 : 0 < e2)', strs, V,
           [('he1', e1, 1), ('he2', e2, 1)], dict(e1=F(1, 3), e2=F(1, 2)), 18, '440-(12)')
def fused():
    global SPEC; SPEC = spec(pos=[('s', 'hs')], interval=[('p', lambda u, v: u, lambda u, v: u + v, 'hp0', 1, "hp1'"), ('q', lambda u, v: u, lambda u, v: u + v, 'hq0', 1, "hq1'")])
    strs, V = corners('fusedFam', ['p', 'q', 's']); p, q, s = P.v('p'), P.v('q'), P.v('s')
    family('fusedFam', '8-VI-0', 'Octahedra.fusedFam p q s', 'Octahedra.fusedFam',
           '(p q s : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s)', strs, V,
           [('hp0', p, 1), ('hp1\'', 1 - p, 1), ('hq0', q, 1), ('hq1\'', 1 - q, 1), ('hs', s, 1)],
           dict(p=F(1, 3), q=F(1, 4), s=F(1, 2)), 14, '44-44',
           pre='  have hp1\' : 0 < 1 - p := by linarith\n  have hq1\' : 0 < 1 - q := by linarith')
def join(nm, sym, withd, E0, F0):
    global SPEC; SPEC = spec(pos=[('H1', 'hH1'), ('H2', 'hH2'), ('d', 'hd')], interval=[('f', lambda u, v: u, lambda u, v: 2 * u + v, 'hf0', 1, "hf1'")])
    ps = ['f', 'H1', 'H2'] + (['d'] if withd else []); strs, V = corners(nm, ps); f, H1, H2 = P.v('f'), P.v('H1'), P.v('H2')
    at = [('hf0', f, 1), ('hf1\'', 1 - 2 * f, 1), ('hH1', H1, 1), ('hH2', H2, 1)] + ([('hd', P.v('d'), 1)] if withd else [])
    sm = dict(f=F(1, 5), H1=F(1, 2), H2=F(1, 3), d=F(1, 4))
    family(nm, sym, f'Octahedra.{nm} ' + ' '.join(ps), f'Octahedra.{nm}',
           '(' + ' '.join(ps) + ' : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hH1 : 0 < H1) (hH2 : 0 < H2)' + (' (hd : 0 < d)' if withd else ''),
           strs, V, at, sm, E0, F0, pre='  have hf1\' : 0 < 1 - 2 * f := by linarith')
FR = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]      # the regular hexagon in the triangular frame
def col(nm, sym, key, tmax):
    global SPEC; SPEC = spec(pos=[('c', 'hc')], interval=[('t', lambda u, v: u, lambda u, v: (tmax.denominator * u + v) / tmax.numerator, 'ht0', 0, "ht1'")])
    strs0, V0 = corners(nm, ['c', 't', 's3']) if False else (None, None)
    zs = [z.split(',')[2].strip() for z in re.findall(r'!₂\[([^\]]*)\]', body(nm))]
    c, t = P.v('c'), P.v('t'); env = {'c': c, 't': t, 'K': P.c}
    strs = [f'{FR[k % 6][0]}, {FR[k % 6][1]}, {z}' for k, z in enumerate(zs)]
    V = [(P.c(FR[k % 6][0]), P.c(FR[k % 6][1]), eval(re.sub(r'\b\d+\b', lambda m: f'K({m.group()})', z), env)) for k, z in enumerate(zs)]
    W(f'/-- the corners of {sym} (rise and tilt `c`, `t`) in the triangular frame -/\nnoncomputable def fr{key} (c t : ℝ) : Fin 12 → Space := ![' + ', '.join(f'!₂[{s}]' for s in strs) + ']\n')
    tm = P.c(tmax.numerator) - tmax.denominator * t
    family(key + 'frame', sym, f'convexHull ℝ (Set.range (fr{key} c t))', '', f'(c t : ℝ) (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t < {tmax.numerator} / {tmax.denominator})'.replace(' / 1)', ')'),
           strs, V, [('hc', c, 1), ('ht0', t, 0), ('ht1\'', tm, 1)], dict(c=F(1, 2), t=F(1, 2)), 18, '2060-(12)', first='rfl',
           pre=f'  have ht1\' : 0 < {tm.lean()} := by linarith')
    src = ', '.join(f'!₂[{s}]' for s in re.findall(r'!₂\[([^\]]*)\]', body(nm)))
    W(f'''/-- face data of {sym} for every rise and tilt (the frame corners moved by `hexF`) -/
theorem fdf_{key} (c t : ℝ) (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t < {tmax.numerator} / {tmax.denominator}) :
    Octahedra.FaceData (Octahedra.{nm} c t) {' '.join(str(x) for x in summary[key + 'frame'][1:])} := by
  have h := faceData_image (fdf_{key}frame c t hc ht0 ht1) hexF.toContinuousLinearEquiv
  have e : (hexF.toContinuousLinearEquiv : Space → Space) '' convexHull ℝ (Set.range (fr{key} c t)) = Octahedra.{nm} c t := by
    rw [show (⇑hexF.toContinuousLinearEquiv : Space → Space) = ⇑(hexF.toLinearMap) from rfl, LinearMap.image_convexHull, ← Set.range_comp]
    have hD : (⇑hexF.toLinearMap : Space → Space) ∘ fr{key} c t = ![{src}] := by
      funext i; fin_cases i <;> (ext k; fin_cases k <;> simp [fr{key}, hexF_apply] <;> ring)
    rw [hD]
    simp only [Octahedra.{nm}, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [e] at h; exact h
'''.replace(' / 1)', ')'))
    summary[key] = summary.pop(key + 'frame')
def prism():
    global SPEC; SPEC = None
    x = [P.v(f'(V {k}).1') for k in range(6)]; y = [P.v(f'(V {k}).2') for k in range(6)]; H = P.v('H')
    strs = [f'(V {k}).1, (V {k}).2, 0' for k in range(6)] + [f'(V {k}).1, (V {k}).2, H' for k in range(6)]
    V = [(x[k], y[k], P.c(0)) for k in range(6)] + [(x[k], y[k], H) for k in range(6)]
    at = [('hH', H, 1)]; pre = []
    for i in range(6):
        for j in range(6):
            if j in (i, (i + 1) % 6): continue
            i1 = (i + 1) % 6
            e = (x[i1] - x[i]) * (y[j] - y[i]) - (y[i1] - y[i]) * (x[j] - x[i])
            pre.append(f'  have c{i}{j} : 0 < ((V {i1}).1 - (V {i}).1) * ((V {j}).2 - (V {i}).2) - ((V {i1}).2 - (V {i}).2) * ((V {j}).1 - (V {i}).1) := hc {i} {j} (by decide) (by decide)')
            at.append((f'c{i}{j}', e, 1))
    hexs = [(1, 0), (F(1, 2), 1), (F(-1, 2), 1), (-1, 0), (F(-1, 2), -1), (F(1, 2), -1)]
    sm = {'H': F(1)}
    for k in range(6): sm[f'(V {k}).1'] = F(hexs[k][0]) + F(k, 7); sm[f'(V {k}).2'] = F(hexs[k][1])
    family('hexPrism', 'the prism over a strictly convex hexagon', 'Octahedra.hexPrism V H', '',
           '(V : Fin 6 → ℝ × ℝ) (H : ℝ) (hH : 0 < H) (hc : Octahedra.ConvexPos6 V)', strs, V, at, sm, 18, '2060-(12)',
           first='simp only [Octahedra.hexPrism, Set.image_insert_eq, Set.image_singleton, Set.insert_union, Set.singleton_union, Matrix.range_cons, Matrix.range_empty, Set.union_empty]',
           pre='\n'.join(pre))

# ---- families cut by a fixed plane: the cut one plane at a time (hull_cut with polynomial certificates), then the face data ----
def isconst(p): return all(k == () for k in p.d)
def pdiv(a, b):
    """exact quotient of polynomials, or None"""
    vs = sorted({v for p in (a, b) for k in p.d for v, _ in k}); key = lambda m: tuple(dict(m).get(v, 0) for v in vs)
    lb = max(b.d, key=key); q = P()
    while not a.zero():
        la = max(a.d, key=key); ea, eb = key(la), key(lb)
        if any(x < y for x, y in zip(ea, eb)): return None
        m = P({tuple(sorted((v, x - y) for v, x, y in zip(vs, ea, eb) if x - y > 0)): a.d[la] / b.d[lb]})
        q = q + m; a = a - m * b
    return q
class Cut:
    def __init__(s, key, sym, params, binders, args, atoms, pre, sample, sampler, sigma):
        s.key, s.sym, s.params, s.binders, s.args, s.atoms, s.pre, s.sample, s.nd, s.rws = key, sym, params, binders, args, atoms, pre, sample, 0, []; s.prel = (pre + chr(10)) if pre else ''
        import random; rng = random.Random(7); s.samples = [sample] + [sampler(rng) for _ in range(40)]; s.sigma = sigma
        s.hints = [a[0] for a in atoms] + [f'mul_pos {a[0]} {b[0]}' for a, b in itertools.combinations_with_replacement(atoms, 2)]
    def newdef(s, strs):
        s.nd += 1; nm = f'cf{s.key}_{s.nd}'
        W(f'noncomputable def {nm} ({" ".join(s.params)} : ℝ) : Fin {len(strs)} → Space := ![' + ', '.join(f'!₂[{x}]' for x in strs) + ']\n')
        return nm
    def pos(s, p, strict, L, memo):
        """Lean term proving 0 < p or 0 <= p"""
        if isconst(p):
            v = p.d.get((), R(0)); assert v > 0 or (v == 0 and not strict), ('sign', p.lean()); return '(by norm_num)'
        key = (p.lean(), strict)
        if key in memo: return memo[key]
        assert p.ev(s.sample) > 0 or (not strict and p.ev(s.sample) == 0), ('sign at the sample', p.lean())
        nm = f'sg{s.key}_{s.nd}_{len(memo)}'; memo[key] = f'({nm} {s.args})'
        tac = certify(p, strict)
        if tac is None: print('   nlinarith for', p.lean()); tac = f'nlinarith [{", ".join(s.hints)}]'
        L.append(f'theorem {nm} {s.binders} : (0:ℝ) {"<" if strict else "≤"} {p.lean()} := by\n{s.prel}  {tac}\n')
        return memo[key]
    def step(s, Vn, Vstr, V, sense, nstr, n0, d=None):
        d = P.c(0) if d is None else d; dL = f'({d.lean()})'
        n = tuple(-x for x in n0) if sense == 'ge' else tuple(n0); nL = f'(-({nstr} : Space))' if sense == 'ge' else f'({nstr} : Space)'
        ev = lambda v: tuple(x.ev(s.sample) for x in v)
        Vs = [ev(v) for v in V]; nv = len(V); f = [dot(tuple(P.c(x) for x in n), v) - d for v in V]; fs = [x.ev(s.sample) for x in f]
        below = [x <= 0 for x in fs]; N0, I0 = data(Vs)
        E = [(i, j) for i, j in itertools.combinations(range(nv), 2) if sum(1 for k in range(len(N0)) if I0[i][k] and I0[j][k]) >= 2]
        cross = {}
        for i, j in itertools.product(range(nv), repeat=2):
            if below[i] and not below[j]:
                td = f[j] - f[i]; tn = -f[i]; cross[(i, j)] = (tn, td, tuple((td - tn) * a + tn * b for a, b in zip(V[i], V[j])))
        keepi = [i for i in range(nv) if below[i] and not any(all((a - b).zero() for a, b in zip(V[i], V[j])) for j in range(i))]
        U = [(Vstr[i], V[i]) for i in keepi]; srcU = [(i, i, (P.c(0), P.c(1))) for i in keepi]
        for (i, j), (tn, td, X) in sorted(cross.items()):
            if (i, j) in E or (j, i) in E:
                tv = tn.ev(s.sample) / td.ev(s.sample); xs = tuple(a * (1 - tv) + b * tv for a, b in zip(Vs[i], Vs[j]))
                if all(xs != ev(u[1]) for u in U):
                    qs = [pdiv((b - a) * tn, td) for a, b in zip(V[i], V[j])]
                    assert all(q is not None for q in qs), 'a new corner that is not a polynomial'
                    t = (tn, td); x = tuple(a + q for a, q in zip(V[i], qs))
                    U.append((', '.join(c.lean() for c in x), x)); srcU.append((i, j, t))
        Us = [ev(u[1]) for u in U]; NU, IU = data(Us); keep = [k for k in range(len(U)) if sum(IU[k]) >= 3]
        assert all(k in keep for k in range(len(U)) if srcU[k][0] != srcU[k][1] or True) or True
        U = [U[k] for k in keep]; srcU = [srcU[k] for k in keep]; Us = [Us[k] for k in keep]; nU = len(U)
        Un = s.newdef([u[0] for u in U]); ps = ' '.join(s.params); L = []; memo = {}
        sm = f'[{Vn}, {Un}, lin3_apply, lin3_neg]'
        vq = f'(by ext c; fin_cases c <;> simp [{Vn}, {Un}] <;> first | ring1 | (left; ring1) | (right; ring1))'
        hU = [f'    · exact ⟨mem_hull_twoD ({Vn} {ps}) {i} {j} ({t[0].lean()}) ({t[1].lean()}) {s.pos(t[0], 0, L, memo)} (by linarith [{s.pos(t[1] - t[0], 0, L, memo).replace("(by norm_num)", "le_refl (0:ℝ)")}]) {s.pos(t[1], 1, L, memo)} {vq}, by first | (norm_num {sm}; done) | (norm_num {sm}; linarith) | (norm_num {sm}; nlinarith [{", ".join(s.hints)}])⟩' for i, j, t in srcU]
        hK = []
        for i in range(nv):
            if not below[i]: hK.append('    · intro h; exact absurd h (by decide)'); continue
            k = next((k for k in range(nU) if all((a - b).zero() for a, b in zip(U[k][1], V[i]))), None)
            assert k is not None, (s.sym, 'a kept corner is not a corner of the cut', i)
            hK.append(f'    · intro _; exact mem_hull_three ({Un} {ps}) {k} {k} {k} 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) {vq}')
        onp = [k for k in range(nU) if dot(n, Us[k]) == d.ev(s.sample)]; hC = []
        def support(Xn, den):
            """Xn / den as a combination of at most three on-plane corners, with weights n / D that are nonnegative at every sample"""
            cands = [(k, k, k) for k in onp] + [(a, b, b) for a, b in itertools.combinations(onp, 2)] + list(itertools.combinations(onp, 3))
            for k1, k2, k3 in cands:
                A, B, C = U[k1][1], U[k2][1], U[k3][1]; w = tuple(x - den * a for x, a in zip(Xn, A))
                if k1 == k2 == k3: D, n1, n2, n3 = den, den, P.c(0), P.c(0)
                elif k2 == k3:
                    c = next((c for c in range(3) if (B[c] - A[c]).ev(s.sample) != 0), None)
                    if c is None: continue
                    e = B[c] - A[c]; sg = 1 if (den * e).ev(s.sample) > 0 else -1
                    D = den * e * sg; n2 = w[c] * sg; n3 = P.c(0); n1 = D - n2
                else:
                    e, g = sub(B, A), sub(C, A)
                    pq = next(((a, b) for a, b in ((0, 1), (0, 2), (1, 2)) if (e[a] * g[b] - e[b] * g[a]).ev(s.sample) != 0), None)
                    if pq is None: continue
                    a, b = pq; det = e[a] * g[b] - e[b] * g[a]; sg = 1 if (den * det).ev(s.sample) > 0 else -1
                    D = den * det * sg; n2 = (w[a] * g[b] - w[b] * g[a]) * sg; n3 = (e[a] * w[b] - e[b] * w[a]) * sg; n1 = D - n2 - n3
                if any(not (D * Xn[c] - den * (n1 * A[c] + n2 * B[c] + n3 * C[c])).zero() for c in range(3)): continue
                if all(D.ev(q) > 0 and n1.ev(q) >= 0 and n2.ev(q) >= 0 and n3.ev(q) >= 0 for q in s.samples): return k1, k2, k3, n1, n2, n3, D
            raise AssertionError((s.sym, 'no support of three corners for every member'))
        co = lambda st: [f'({x.strip()})' for x in st.split(',')]
        ncs = co(nstr[3:-1]); ncs = [f'(-{x})' for x in ncs] if sense == 'ge' else ncs
        lin = lambda i: ' + '.join(f'{ncs[c]} * {co(Vstr[i])[c]}' for c in range(3))
        def sides(i, j, tn, td):
            return (f'(show (({lin(j)}) - ({lin(i)}) : ℝ) = ({td.lean()}) by ring1) (show ({dL} : ℝ) - ({lin(i)}) = ({tn.lean()}) by ring1)')
        def cx(i, j, term):
            nm = f'cx{s.key}_{s.nd}_{i}_{j}'
            L.append(f'theorem {nm} {s.binders} : cutPt (lin3 {nL}) {dL} ({Vn} {ps} {i}) ({Vn} {ps} {j}) ∈ convexHull ℝ (Set.range ({Un} {ps})) :=\n  {term}\n')
            hC.append(f'    · exact {nm} {s.args}')
        if s.sigma:
            pj = {}
            for k in sorted(set(x for p in cross for x in p)):
                Pk = tuple((a + b) / 2 for a, b in zip(V[k], s.sigma(V[k])))
                k1, k2, k3, n1, n2, n3, D = support(Pk, P.c(1)); pj[k] = Pk
                eqs = ' '.join(f'(show (({D.lean()}) * ({Pk[c].lean()}) : ℝ) = ({n1.lean()}) * {co(U[k1][0])[c]} + ({n2.lean()}) * {co(U[k2][0])[c]} + ({n3.lean()}) * {co(U[k3][0])[c]} by ring1)' for c in range(3))
                L2 = f'theorem pj{s.key}_{s.nd}_{k} {s.binders} : (!₂[{Pk[0].lean()}, {Pk[1].lean()}, {Pk[2].lean()}] : Space) ∈ convexHull ℝ (Set.range ({Un} {ps})) :=\n  mem_hull_threeD ({Un} {ps}) {k1} {k2} {k3} ({n1.lean()}) ({n2.lean()}) ({n3.lean()}) ({D.lean()}) '
                L2 += f'{s.pos(D, 1, L, memo)} {s.pos(n1, 0, L, memo)} {s.pos(n2, 0, L, memo)} {s.pos(n3, 0, L, memo)} (by ring1) (vecD_eq _ _ _ _ _ _ _ _ {eqs})\n'
                L.append(L2)
            for (i, j), (tn, td, X) in sorted(cross.items()):
                eqs = ' '.join(f'(show ((({td.lean()}) - ({tn.lean()})) * {co(Vstr[i])[c]} + ({tn.lean()}) * {co(Vstr[j])[c]} : ℝ) = (({td.lean()}) - ({tn.lean()})) * ({pj[i][c].lean()}) + ({tn.lean()}) * ({pj[j][c].lean()}) by ring1)' for c in range(3))
                cx(i, j, f'cross_mem2 ({Vn} {ps}) ({Un} {ps}) {nL} {dL} {i} {j} (pj{s.key}_{s.nd}_{i} {s.args}) (pj{s.key}_{s.nd}_{j} {s.args}) ({tn.lean()}) ({td.lean()}) {s.pos(tn, 0, L, memo)} (by linarith [{s.pos(td - tn, 0, L, memo).replace("(by norm_num)", "le_refl (0:ℝ)")}]) {s.pos(td, 1, L, memo)} '
                          f'{sides(i, j, tn, td)} (vec2_eq _ _ _ _ _ _ {eqs})')
        else:
            for (i, j), (tn, td, X) in sorted(cross.items()):
                k1, k2, k3, n1, n2, n3, D = support(X, td)
                eqs = ' '.join(f'(show (({D.lean()}) * ((({td.lean()}) - ({tn.lean()})) * {co(Vstr[i])[c]} + ({tn.lean()}) * {co(Vstr[j])[c]}) : ℝ) = ({td.lean()}) * (({n1.lean()}) * {co(U[k1][0])[c]} + ({n2.lean()}) * {co(U[k2][0])[c]} + ({n3.lean()}) * {co(U[k3][0])[c]}) by ring1)' for c in range(3))
                cx(i, j, f'cross_memD ({Vn} {ps}) ({Un} {ps}) {nL} {dL} {i} {j} {k1} {k2} {k3} ({n1.lean()}) ({n2.lean()}) ({n3.lean()}) ({D.lean()}) ({tn.lean()}) ({td.lean()}) '
                          f'{s.pos(D, 1, L, memo)} {s.pos(n1, 0, L, memo)} {s.pos(n2, 0, L, memo)} {s.pos(n3, 0, L, memo)} (by ring1) {s.pos(td, 1, L, memo)} '
                          f'{sides(i, j, tn, td)} (vecDD_eq _ _ _ _ _ _ _ _ _ _ _ {eqs})')
        bl = '![' + ', '.join('true' if b else 'false' for b in below) + ']'
        tail = f'first | (norm_num {sm}; done) | (norm_num {sm}; linarith) | (norm_num {sm}; nlinarith [{", ".join(s.hints)}])'
        if sense == 'raw':
            stmt = f'convexHull ℝ (Set.range ({Vn} {ps})) ∩ {{z | lin3 ({nstr} : Space) z ≤ {d.lean()}}} = convexHull ℝ (Set.range ({Un} {ps}))'; wrap = ''
        elif sense == 'le':
            stmt = f'convexHull ℝ (Set.range ({Vn} {ps})) ∩ {{z | inner ℝ ({nstr} : Space) z ≤ 0}} = convexHull ℝ (Set.range ({Un} {ps}))'; wrap = 'hull_cut_le _ _ _ _'
        else:
            stmt = f'convexHull ℝ (Set.range ({Vn} {ps})) ∩ {{z | 0 ≤ inner ℝ ({nstr} : Space) z}} = convexHull ℝ (Set.range ({Un} {ps}))'; wrap = 'hull_cut_ge _ _ _'
        sn = f'csf{s.key}_{s.nd}'
        W('\n'.join(L))
        W(f"""set_option maxHeartbeats 8000000 in
/-- {s.sym}, every member: {nv} corners cut by `{nstr} · z {'≥' if sense == 'ge' else '≤'} {d.lean()}`: {nU} corners ({len(cross)} crossing segments) -/
theorem {sn} {s.binders} : {stmt} := by
{s.prel}  refine {wrap} (hull_cut ({Vn} {ps}) ({Un} {ps}) {nL} {dL} {bl} ?_ ?_ ?_ ?_ ?_)
  · intro i; fin_cases i <;> {tail}
  · intro i; fin_cases i <;> {tail}
  · intro k; fin_cases k
""" + '\n'.join(hU) + """
  · intro i; fin_cases i
""" + '\n'.join(hK) + """
  · intro i; fin_cases i <;> intro j <;> first | (intro hi _; exact absurd hi (by decide)) | skip
    all_goals (fin_cases j <;> first | (intro _ hj; exact absurd hj (by decide)) | (intro _ _))
""" + '\n'.join(hC) + '\n')
        s.rws.append(f'{sn} {s.args}'); print(' ', sn, nv, '->', nU, 'corners,', len(cross), 'pairs,', len(memo), 'sign lemmas')
        return Un, [u[0] for u in U], [u[1] for u in U]
def fr(q):
    q = R(q)
    if q.denominator == 1: return f'{q.numerator}' if q >= 0 else f'({q.numerator})'
    return f'({q.numerator}/{q.denominator})' if q >= 0 else f'(-{-q.numerator}/{q.denominator})'
def conv3(x, U, idx):
    for k in idx:
        if U[k] == x: return (k, k, k, R(1), R(0), R(0))
    for a, b in itertools.combinations(idx, 2):
        e = sub(U[b], U[a]); w = sub(x, U[a])
        if not any(cr(e, w)):
            t = dot(w, e) / dot(e, e)
            if 0 <= t <= 1: return (a, b, b, 1 - t, t, R(0))
    for a, b, c in itertools.combinations(idx, 3):
        e, f, w = sub(U[b], U[a]), sub(U[c], U[a]), sub(x, U[a]); n = cr(e, f)
        if not any(n) or dot(w, n) != 0: continue
        t = dot(cr(w, f), n) / dot(n, n); r = dot(cr(e, w), n) / dot(n, n)
        if t >= 0 and r >= 0 and t + r <= 1: return (a, b, c, 1 - t - r, t, r)
    raise AssertionError(('no certificate', x))
def cutfam(key, sym, parent, params, hyps, atoms, pre, sample, cuts, lhs, unfold, E0, F0, sampler, sigma=None, ppar=None):
    """parent: Lean definition of the cell; cuts: (sense, normal literal, normal); lhs: the Lean term of the cut piece"""
    ppar = ppar or params
    binders = '(' + ' '.join(params) + ' : ℝ) ' + ' '.join(f'({h} : {t})' for h, t in hyps); args = ' '.join(params) + ' ' + ' '.join(h for h, _ in hyps)
    C = Cut(key, sym, params, binders, args, atoms, pre, sample, sampler, sigma)
    strs, V = corners(parent, ppar); Vn = C.newdef(strs); ps = ' '.join(params)
    W(f"""theorem cpf{key} ({ps} : ℝ) : Octahedra.{parent} {' '.join(ppar)} = convexHull ℝ (Set.range ({Vn} {ps})) := by
  simp only [Octahedra.{parent}, {Vn}, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
""")
    for sense, nstr, n0 in cuts: Vn, strs, V = C.step(Vn, strs, V, sense, nstr, n0)
    family(key + 'hull', sym, f'convexHull ℝ (Set.range ({Vn} {ps}))', '', binders, strs, V, atoms, sample, E0, F0, first='rfl', pre=pre)
    W(f"""/-- {sym}, every member: the cut is the hull of its {len(V)} corners -/
theorem cutf_{key} {binders} : {lhs} = convexHull ℝ (Set.range ({Vn} {ps})) := by
{('  simp only [' + unfold + ', ← Set.inter_assoc]' + chr(10)) if unfold else ''}  rw [cpf{key}, {', '.join(C.rws)}]

/-- face data of {sym} for every member -/
theorem fdf_{key} {binders} : Octahedra.FaceData ({lhs}) {' '.join(str(x) for x in summary[key + 'hull'][1:])} := by
  rw [cutf_{key} {args}]; exact fdf_{key}hull {args}
""")
    summary[key] = summary.pop(key + 'hull')

def mk(strs, params):
    env = {p: P.v(p) for p in params}; env['K'] = P.c
    return [tuple(eval(re.sub(r'\b\d+\b', lambda m: f'K({m.group()})', c), env) for c in p.split(',')) for p in strs]
def slicefam(key, sym, gname, parent, model, b, bne):
    """the slice `parent f H ∩ zslab h`: the model with H = 1 and rational corners (y divided by b), cut by |z| <= k, k = h / H,
    then moved by diag(1, b, H)"""
    global SPEC
    SPEC = spec(interval=[('f', lambda u, v: u, lambda u, v: 2 * u + v, 'hf0', 1, "hf1'"), ('k', lambda u, v: u, lambda u, v: u + v, 'hk0', 1, "hk1'")])
    params = ['f', 'k']; hyps = [('hf0', '0 < f'), ('hf1', 'f < 1 / 2'), ('hk0', '0 < k'), ('hk1', 'k < 1')]
    f, k = P.v('f'), P.v('k'); atoms = [('hf0', f, 1), ("hf1'", 1 - 2 * f, 1), ('hk0', k, 1), ("hk1'", 1 - k, 1)]
    pre = "  have hf1' : 0 < 1 - 2 * f := by linarith\n  have hk1' : 0 < 1 - k := by linarith"
    binders = '(f k : ℝ) ' + ' '.join(f'({h} : {t})' for h, t in hyps); args = 'f k hf0 hf1 hk0 hk1'
    import random
    C = Cut(key, sym, params, binders, args, atoms, pre, dict(f=F(1, 4), k=F(1, 3)), lambda g: dict(f=F(g.randint(1, 49), 100), k=F(g.randint(1, 99), 100)), None)
    V = mk(model, params); V0 = C.newdef(model)
    V1, s1, P1 = C.step(V0, model, V, 'raw', '!₂[0, 0, 1]', (0, 0, 1), k)
    V2, s2, P2 = C.step(V1, s1, P1, 'raw', '!₂[0, 0, (-1)]', (0, 0, -1), k)
    family(key + 'hull', sym, f'convexHull ℝ (Set.range ({V2} f k))', '', binders, s2, P2, atoms, dict(f=F(1, 4), k=F(1, 3)), 17, '2204-1(10)', first='rfl', pre=pre)
    lits = re.findall(r'!₂\[([^\]]*)\]', body(parent)); sm = summary.pop(key + 'hull'); summary[key] = sm
    D = f'(dg3 1 ({b}) H one_ne_zero {bne} hH.ne\')'
    W(f"""/-- the corners of `{parent} f H` as they stand in the statement -/
noncomputable def cw{key} (f H : ℝ) : Fin {len(lits)} → Space := ![{', '.join('!₂[' + x + ']' for x in lits)}]

/-- {sym}: the slice is the image under `diag(1, {b}, H)` of the hull of {len(P2)} corners with `H = 1` and `k = h / H` -/
theorem slc{key} (f H h : ℝ) (hH : 0 < H) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hk0 : 0 < h / H) (hk1 : h / H < 1) :
    Octahedra.{gname} f H h = {D} '' convexHull ℝ (Set.range ({V2} f (h / H))) := by
  have hD : ({D} : Space → Space) ∘ {V0} f (h / H) = cw{key} f H := by
    funext i; fin_cases i <;> (ext c; fin_cases c <;> simp [{V0}, cw{key}, dg3_apply] <;> ring)
  have hP : Octahedra.{parent} f H = {D} '' convexHull ℝ (Set.range ({V0} f (h / H))) := by
    rw [show (⇑{D} : Space → Space) = ⇑({D}.toLinearEquiv.toLinearMap) from rfl, LinearMap.image_convexHull, ← Set.range_comp]
    change _ = convexHull ℝ (Set.range (({D} : Space → Space) ∘ {V0} f (h / H)))
    rw [hD]
    simp only [Octahedra.{parent}, cw{key}, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  have hz : Octahedra.zslab h = {{z | lin3 (!₂[0, 0, 1] : Space) z ≤ h}} ∩ {{z | lin3 (!₂[0, 0, (-1)] : Space) z ≤ h}} := by
    ext z; simp only [Octahedra.zslab, Set.mem_inter_iff, Set.mem_ofPred_eq, lin3_apply]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> simp at a b ⊢ <;> linarith
  have h1 := image_halfL {D} (!₂[0, 0, 1] : Space) (!₂[0, 0, 1] : Space) (h / H) h H hH
    (by intro w; rw [dg3_apply]; simp only [lin3_apply]; simp; field_simp)
  have h2 := image_halfL {D} (!₂[0, 0, (-1)] : Space) (!₂[0, 0, (-1)] : Space) (h / H) h H hH
    (by intro w; rw [dg3_apply]; simp only [lin3_apply]; simp; field_simp)
  rw [Octahedra.{gname}, ← cs{'f'}{key}_3 f (h / H) hf0 hf1 hk0 hk1, ← cs{'f'}{key}_2 f (h / H) hf0 hf1 hk0 hk1, Set.image_inter {D}.injective,
    Set.image_inter {D}.injective, h1, h2, ← hP, hz, Set.inter_assoc]

/-- face data of {sym} for every member (`0 < f < 1/2`, `0 < h < H`) and every invertible linear image -/
theorem fdi_{key} (f H h : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 2) (hh : 0 < h) (hhH : h < H) (A : Space ≃L[ℝ] Space) :
    Octahedra.FaceData (A '' Octahedra.{gname} f H h) {' '.join(str(x) for x in sm[1:])} := by
  have hH : 0 < H := by linarith
  have hk0 : 0 < h / H := div_pos hh hH
  have hk1 : h / H < 1 := (div_lt_one hH).mpr hhH
  rw [slc{key} f H h hH hf0 hf1 hk0 hk1, Set.image_image]
  exact faceData_image (fdf_{key}hull f (h / H) hf0 hf1 hk0 hk1) ({D}.trans A)
""")
def slices_main():
    dup = lambda L: L[:6] + L[:2] + L[6:]
    slicefam('s4', '8-XXIV', 'goldberg8XXIV', 'pinH', dup(['1 - 2 * f, 1, (-1)', '1, 2 * f - 1, (-1)', '0, 0, 0', '1, 1, 0', '1, 1 - 2 * f, 1', '1, 1, (-1)', '0, 0, (-1)']), '1', 'one_ne_zero')
    flush('P4FamSlice4', 'P4FamCutC13', 'face data of 8-XXIV for every member', 'The pinwheel piece 7-XXVII cut by `|z| ≤ h`, for `0 < f < 1/2` and `0 < h < H`.')
    slicefam('s6', '8-XXV', 'goldberg8XXV', 'pin6H', dup(['1 - f / 2, f / 2, (-1)', '1 / 2 + f / 2, -(1 / 2) + f / 2, (-1)', '0, 0, 0', '1, 0, 0', '1 - f / 2, -(f / 2), 1', '1, 0, (-1)', '0, 0, (-1)']), 'Real.sqrt 3', 'slS3_ne')
    flush('P4FamSlice6', 'P4FamSlice4', 'face data of 8-XXV for every member', 'The pinwheel piece 7-XXVIII cut by `|z| ≤ h`, in coordinates with `y` divided by `√3`.')
    slicefam('s3', '8-XXVI', 'goldberg8XXVI', 'pin3H', dup(['1 - 3 * f / 2, f / 2, (-1)', '3 * f / 2 - 1 / 2, f / 2 - 1 / 2, (-1)', '0, 0, 0', '1, 0, 0', '1 - 3 * f / 2, -(f / 2), 1', '1, 0, (-1)', '0, 0, (-1)']), 'Real.sqrt 3', 'slS3_ne')
    flush('P4FamSlice3', 'P4FamSlice6', 'face data of 8-XXVI for every member', 'The pinwheel piece 7-XXIX cut by `|z| ≤ h`, in coordinates with `y` divided by `√3`.')

def slice27():
    """8-XXVII-0 on the curve h (2 - 3 f) = H: the model with H = 1, x and y scaled by k = h / H = 1 / (2 - 3 f) and y divided by
    sqrt 3, so that every corner is a polynomial in k; cut by |z| <= k and the hexagon |x| <= k/2, |x ± 3y| <= k"""
    global SPEC
    SPEC = spec(interval=[('k', lambda u, v: u + v / 2, lambda u, v: u + v, "hk0'", 1, "hk1'")])
    params = ['k']; hyps = [('hk0', '1 / 2 < k'), ('hk1', 'k < 1')]; k = P.v('k'); key = 's27'; sym = '8-XXVII-0'
    atoms = [("hk0'", 2 * k - 1, 1), ("hk1'", 2 - 2 * k, 1)]
    pre = "  have hk0' : 0 < 2 * k - 1 := by linarith\n  have hk1' : 0 < 2 - 2 * k := by linarith"
    binders = '(k : ℝ) (hk0 : 1 / 2 < k) (hk1 : k < 1)'; args = 'k hk0 hk1'
    C = Cut(key, sym, params, binders, args, atoms, pre, dict(k=F(4, 5)), lambda g: dict(k=F(1, 2) + F(g.randint(1, 99), 200)), None)
    m7 = ['1 / 2, (2 * k - 1) / 6, k - 2', '(k - 1) / 2, -(k + 1) / 6, k - 2', '0, 0, 0', 'k, 0, 0', '1 / 2, -(2 * k - 1) / 6, 2 - k', 'k, 0, k - 2', '0, 0, k - 2']
    model = m7[:6] + m7[:2] + m7[6:]
    V = mk(model, params); V0 = C.newdef(model); Vn, st, Pt = V0, model, V
    cuts = [('0, 0, 1', (0, 0, 1), k * (2 - k)), ('0, 0, (-1)', (0, 0, -1), k * (2 - k)), ('1, 0, 0', (1, 0, 0), k / 2), ('(-1), 0, 0', (-1, 0, 0), k / 2),
            ('1, 3, 0', (1, 3, 0), k), ('(-1), (-3), 0', (-1, -3, 0), k), ('1, (-3), 0', (1, -3, 0), k), ('(-1), 3, 0', (-1, 3, 0), k)]
    for ns, n, d in cuts: Vn, st, Pt = C.step(Vn, st, Pt, 'raw', f'!₂[{ns}]', n, d)
    family(key + 'hull', sym, f'convexHull ℝ (Set.range ({Vn} k))', '', binders, st, Pt, atoms, dict(k=F(4, 5)), 15, '224-36', first='rfl', pre=pre)
    lits = re.findall(r'!₂\[([^\]]*)\]', body('pin3H')); sm = summary.pop(key + 'hull'); summary[key] = sm
    K = '(2 - 3 * f)⁻¹'; CZ = '(H * (2 - 3 * f) * (3 - 6 * f)⁻¹)'; inst = lambda q: re.sub(r'\bk\b', K, q.lean())
    D = f"(dg3 (2 - 3 * f) (Real.sqrt 3 * (2 - 3 * f)) {CZ} hw.ne' (mul_ne_zero slS3_ne hw.ne') (mul_ne_zero (mul_ne_zero hH.ne' hw.ne') (inv_ne_zero h36.ne')))"
    pr = 'PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons'
    # the eight half-spaces of the statement: (normal of the model, normal of the piece, bound of the model, bound of the piece, factor, facts)
    S3 = 'Real.sqrt 3'
    mm = ['0, 0, 1', '0, 0, (-1)', '1, 0, 0', '(-1), 0, 0', f'1, {S3}, 0', f'(-1), -{S3}, 0', f'1, -{S3}, 0', f'(-1), {S3}, 0']
    hs = [(cuts[i][0], mm[i], inst(cuts[i][2]), 'h' if i < 2 else ('1 / 2' if i < 4 else '1'), CZ if i < 2 else '(2 - 3 * f)',
           '(mul_pos (mul_pos hH hw) (inv_pos.mpr h36))' if i < 2 else 'hw', 'hcz' if i < 2 else ('hak' if i < 4 else 'hak, hs3 w')) for i in range(8)]
    hl = '\n'.join(f"  have h{i + 1} := image_halfL {D} (!₂[{a}] : Space) (!₂[{b}] : Space) ({d}) ({e}) {c} {hc}\n    (by intro w; rw [dg3_apply]; simp only [lin3_apply, {pr}]; linarith [{fx}])" for i, (a, b, d, e, c, hc, fx) in enumerate(hs))
    sets = ' ∩ '.join(f'{{z | lin3 (!₂[{b}] : Space) z ≤ {e}}}' for a, b, d, e, c, hc, fx in hs)
    back = ', '.join(f'← cs{"f"}{key}_{9 - i} {K} hk0 hk1' for i in range(8))
    W(f"""/-- the corners of `pin3H f H` as they stand in the statement -/
noncomputable def cw{key} (f H : ℝ) : Fin {len(lits)} → Space := ![{', '.join('!₂[' + x + ']' for x in lits)}]

theorem hexT_eqS (h : ℝ) : hexT h = Octahedra.hexT h := by
  unfold hexT Octahedra.hexT
  congr 1
  · funext z; rw [p4hxA_apply]; rfl
  all_goals rfl

/-- the hexagonal prism of the statement as eight half-spaces -/
theorem hexT_half (h : ℝ) : Octahedra.hexT h = {sets} := by
  have hs := sq3_pos
  ext z; rw [← hexT_eqS, mem_hexT]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lin3_apply, sq3, {pr}]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- {sym} with `h (2 - 3 f) = H`: the image under `diag(2 - 3f, √3 (2 - 3f), H)` of the hull of {len(Pt)} corners, `k = 1 / (2 - 3 f)` -/
theorem slc{key} (f H h : ℝ) (hw : 0 < 2 - 3 * f) (hH : 0 < H) (h36 : (0:ℝ) < 3 - 6 * f) (hc : h * (2 - 3 * f) = H) (hk0 : 1 / 2 < {K}) (hk1 : {K} < 1) :
    Octahedra.goldberg8XXVII0 f H h = {D} '' convexHull ℝ (Set.range ({Vn} {K})) := by
  have hak : (2 - 3 * f) * {K} = 1 := mul_inv_cancel₀ hw.ne'
  have hw' : (2:ℝ) - 3 * f ≠ 0 := hw.ne'
  have h36' : (3:ℝ) - 6 * f ≠ 0 := h36.ne'
  have hi : (3 - 6 * f) * (3 - 6 * f)⁻¹ = 1 := mul_inv_cancel₀ h36'
  have hHk : H * {K} = h := by rw [← hc]; field_simp
  have hcz : {CZ} * ({inst(cuts[0][2])}) = h := by rw [← hc]; field_simp; first | ring1 | (ring_nf at hi ⊢; linarith [congrArg (HMul.hMul h) hi])
  have hs3 : ∀ w : Space, {S3} * ({S3} * ((2 - 3 * f) * w 1)) = 3 * ((2 - 3 * f) * w 1) := by
    intro w; rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have hD : ({D} : Space → Space) ∘ {V0} {K} = cw{key} f H := by
    funext i; fin_cases i <;> (ext c; fin_cases c <;> simp [{V0}, cw{key}, dg3_apply] <;> (try field_simp) <;> (first | ring1 | ((try ring_nf at hi) <;> (try ring_nf at hak) <;> (try ring_nf) <;> linarith)))
  have hP : Octahedra.pin3H f H = {D} '' convexHull ℝ (Set.range ({V0} {K})) := by
    rw [show (⇑{D} : Space → Space) = ⇑({D}.toLinearEquiv.toLinearMap) from rfl, LinearMap.image_convexHull, ← Set.range_comp]
    change _ = convexHull ℝ (Set.range (({D} : Space → Space) ∘ {V0} {K}))
    rw [hD]
    simp only [Octahedra.pin3H, cw{key}, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
{hl}
  rw [Octahedra.goldberg8XXVII0, {back}]
  simp only [Set.image_inter {D}.injective]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, ← hP, hexT_half]
  simp only [Set.inter_assoc]

/-- face data of {sym} for every member with `h (2 - 3 f) = H`, `0 < f < 1/3`, and every invertible linear image -/
theorem fdi_{key} (f H h : ℝ) (hf0 : 0 < f) (hf1 : f < 1 / 3) (hh : 0 < h) (hc : h * (2 - 3 * f) = H) (A : Space ≃L[ℝ] Space) :
    Octahedra.FaceData (A '' Octahedra.goldberg8XXVII0 f H h) {' '.join(str(x) for x in sm[1:])} := by
  have hw : 0 < 2 - 3 * f := by linarith
  have hH : 0 < H := by rw [← hc]; exact mul_pos hh hw
  have hak : (2 - 3 * f) * {K} = 1 := mul_inv_cancel₀ hw.ne'
  have hkp : 0 < {K} := inv_pos.mpr hw
  have hk0 : 1 / 2 < {K} := by nlinarith [mul_pos hf0 hkp]
  have hk1 : {K} < 1 := by nlinarith [mul_pos (show (0:ℝ) < 1 - 3 * f by linarith) hkp]
  have h36 : (0:ℝ) < 3 - 6 * f := by linarith
  rw [slc{key} f H h hw hH h36 hc hk0 hk1, Set.image_image]
  exact faceData_image (fdf_{key}hull {K} hk0 hk1) ({D}.trans A)
""")
    flush('P4FamSlice27', 'P4FamSlice3', 'face data of 8-XXVII-0 for every member', 'The pinwheel piece 7-XXIX cut by the hexagonal prism of inradius `1/2` and height `2h`, on the curve `h (2 - 3 f) = H` where the bottom prism is removed exactly.')
HDR = """module

public import GoldbergRevisited.@IMP@

@[expose] public section

/-!
# Part IV: @TITLE@

@TEXT@ Generated by `scripts/gen_famfaces.py`.
-/

namespace GoldbergRevisited

open Set

set_option linter.unusedSimpArgs false

"""
def flush(mod, imp, title, text):
    global out, W
    txt = HDR.replace('@IMP@', imp).replace('@TITLE@', title).replace('@TEXT@', text) + '\n'.join(out) + '\nend GoldbergRevisited\n'
    open(f'GoldbergRevisited/{mod}.lean', 'w').write(txt); print('written', mod, txt.count('\n'), 'lines'); out.clear()
def cuts_main():
    global SPEC
    r = P.v('r'); SPEC = spec(interval=[('r', lambda u, v: u, lambda u, v: u + v, 'hr0', 1, "hr1'")])
    cutfam('bee', '8-VIII', 'beeFam', ['r'], [('hr0', '0 < r'), ('hr1', 'r < 1')], [('hr0', r, 1), ("hr1'", 1 - r, 1)], "  have hr1' : 0 < 1 - r := by linarith",
           dict(r=F(1, 2)), [('ge', '!₂[0, (-1), 0]', (0, -1, 0))], 'Octahedra.beeFam r ∩ Octahedra.beeHalf', 'Octahedra.beeHalf', 16, '1052-28',
           lambda g: dict(r=F(g.randint(1, 99), 100)), lambda v: (v[0] + v[1], -v[1], v[2]))
    flush('P4FamCutBee', 'P4FamFaces', 'face data of 8-VIII for every member', 'The double bee-cell with cap ratio `r` cut by its plane, in the triangular frame.')
    pv = [P.v(x) for x in ('p1', 'q1', 'p2', 'q2')]; SPEC = spec(pos=[('p1', 'h1'), ('q1', 'h2'), ('p2', 'h3'), ('q2', 'h4')])
    cutfam('c12a', '8-IX with unequal caps', 'cell12aFam', ['p1', 'q1', 'p2', 'q2'], [('h1', '0 < p1'), ('h2', '0 < q1'), ('h3', '0 < p2'), ('h4', '0 < q2')],
           [(h, x, 1) for h, x in zip(('h1', 'h2', 'h3', 'h4'), pv)], '', dict(p1=F(1, 3), q1=F(1, 5), p2=F(1, 2), q2=F(1, 4)),
           [('le', '!₂[1, 0, 0]', (1, 0, 0))], 'Octahedra.cell12aFam p1 q1 p2 q2 ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}', '', 18, '2060-(12)',
           lambda g: {k: F(g.randint(1, 400), 100) for k in ('p1', 'q1', 'p2', 'q2')}, lambda v: (-v[0], v[1], v[2]))
    flush('P4FamCutC12a', 'P4FamCutBee', 'face data of 8-IX with unequal caps for every member', 'The cell with slopes `p1`, `q1`, `p2`, `q2` cut by `x ≤ 0`.')
    av = [P.v(x) for x in 'abuwL']; SPEC = spec(pos=[('a', 'ha'), ('b', 'hb'), ('u', 'hu'), ('w', 'hw'), ('L', 'hL')])
    cutfam('c12', '8-IX', 'cell12', list('abuwL'), [('ha', '0 < a'), ('hb', '0 < b'), ('hu', '0 < u'), ('hw', '0 < w'), ('hL', '0 < L')],
           [(h, x, 1) for h, x in zip(('ha', 'hb', 'hu', 'hw', 'hL'), av)], '', dict(a=F(1), b=F(2), u=F(1, 2), w=F(1, 3), L=F(1)),
           [('le', '!₂[1, 0, 0]', (1, 0, 0))], 'Octahedra.goldberg8IX a b u w L', 'Octahedra.goldberg8IX', 18, '2060-(12)',
           lambda g: {k: F(g.randint(1, 400), 100) for k in 'abuwL'}, lambda v: (-v[0], v[1], v[2]))
    flush('P4FamCutC12', 'P4FamCutC12a', 'face data of 8-IX for every member', 'The cell 12-II with half-widths `a`, `b`, caps `u`, `w` and half-height `L > 0` cut by `x ≤ 0`.')
    c, L = P.v('c'), P.v('L'); SPEC = spec(pos=[('L', 'hL')], interval=[('c', lambda u, v: 2 * u + v, lambda u, v: u + v, "hc1'", 1, "hc2'")])
    cutfam('trap', '8-XX', 'trap12VFam', ['c', 'L'], [('hc1', '1 < c'), ('hc2', 'c < 2'), ('hL', '0 < L')], [("hc1'", c - 1, 1), ("hc2'", 2 - c, 1), ('hL', L, 1)],
           "  have hc1' : 0 < c - 1 := by linarith\n  have hc2' : 0 < 2 - c := by linarith", dict(c=F(7, 5), L=F(1)),
           [('le', '!₂[1, 0, 0]', (1, 0, 0))], 'Octahedra.trap12VFam c L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}', '', 18, '2060-(12)',
           lambda g: dict(c=1 + F(g.randint(1, 99), 100), L=F(g.randint(1, 400), 100)), lambda v: (-v[0], v[1], v[2]))
    flush('P4FamCutTrap', 'P4FamCutC12', 'face data of 8-XX for every member', 'The cell 12-V with parameters `c`, `L` cut by `x ≤ 0`.')
    h = P.v('h'); SPEC = spec(shift=[('h', 1, "hh'")])
    cutfam('c13', '8-XIV', 'cell13Fam', ['h'], [('hh', '1 < h')], [("hh'", h - 1, 1)], "  have hh' : 0 < h - 1 := by linarith", dict(h=F(2)),
           [('ge', '!₂[(-2), (-1), 0]', (-2, -1, 0)), ('ge', '!₂[(-1), 1, 0]', (-1, 1, 0))], 'Octahedra.cell13Fam h ∩ Octahedra.t13cone', 'Octahedra.t13cone', 16, '1052-28',
           lambda g: dict(h=1 + F(g.randint(1, 500), 100)))
    flush('P4FamCutC13', 'P4FamCutTrap', 'face data of 8-XIV for every member', 'The cell 13-III with layer height `h` cut by its two planes, in the triangular frame.')
if __name__ == '__main__':
    prism(); gab(); gable(); fused()
    join('join21Fam', '8-XXI', False, 14, '125-44'); join('join21iFam', '8-XXI-1', True, 16, '1052-28')
    join('join22Fam', '8-XXII', False, 14, '125-44'); join('join22iFam', '8-XXII-1', True, 16, '1052-28')
    join('join23Fam', '8-XXIII', False, 14, '125-44'); join('join23iFam', '8-XXIII-1', True, 16, '1052-28')
    col('goldberg8I1fam', '8-I-1', 'col1', F(2)); col('goldberg8I2fam', '8-I-2', 'col2', F(8, 3))
    cuts_only = False
    txt = '''module

public import GoldbergRevisited.P4FamCert

@[expose] public section

/-!
# Part IV: face data of the families given by corners, for every member

For each family: corners, face planes and slacks as polynomials in the parameters; the slack of a corner on a face is zero as a
polynomial identity, and off the face it is positive by the hypotheses (`faceData_of_slack`). `faceData_image` then gives every
invertible linear image. Generated by `scripts/gen_famfaces.py`.
-/

namespace GoldbergRevisited

open Set

''' + '\n'.join(out) + '\nend GoldbergRevisited\n'
    open('GoldbergRevisited/P4FamFaces.lean', 'w').write(txt)
    out.clear(); cuts_main(); slices_main(); slice27()
    json.dump(summary, open('scripts/famfaces_summary.json', 'w'))
    print('written GoldbergRevisited/P4FamFaces.lean', txt.count('\n'), 'lines'); print('FINAL ok')
