"""Part IV (24 Dec 2026): generate the modules GoldbergRevisited/P4CutF*.lean: for every one-member piece of Part IV that is a
cell cut by planes, (1) its corner list, proved equal to the cut, and (2) its face data (Octahedra.FaceData).
(1) Each cut is one step: the hull of the corners V cut by a half-space is the hull of the corners U (hull_cut, P4CutCert.lean,
from convexHull_inter_halfSpace). The certificates are computed here in exact arithmetic (Fractions): which corners are kept;
for each corner of U the two corners of V whose segment carries it; for each kept corner its place in U; and for each pair of
corners of V on opposite sides of the plane, the weights that put the crossing point of their segment in the hull of at most
three corners of U. (2) The face planes, incidences, counts and face-vertex formula as in gen_facedata.py, asserted against
Goldberg's printed edges and formula before any Lean is written. The cuts are read from GoldbergRevisited/Statement.lean.
8-XIII (corners in Q(sqrt 2)) is cut in rational coordinates and moved by diag(sqrt 2, sqrt 2, 1); 8-XIV is cut in the
triangular frame. Usage (in the entry directory): python3 scripts/gen_cutfaces.py. With Claude (Anthropic)."""
import re, itertools, json, sys
from fractions import Fraction as R
from collections import Counter
S = open('GoldbergRevisited/Statement.lean').read()
def body(name):
    m = re.search(r'^(?:noncomputable )?def ' + name + r'\b[^\n]*?:=\s*(.*?)\n\s*\n', S, re.M | re.S)
    assert m, name
    return ' '.join(m.group(1).split())
def ev(e):
    return eval(re.sub(r'\d+', lambda m: f'R({m.group()})', e), {'R': R})
def pts_of(text): return re.findall(r'!₂\[([^\]]*)\]', text)
def cr(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
dot = lambda a, b: sum(x * y for x, y in zip(a, b))
def fr(q):
    q = R(q)
    if q.denominator == 1: return f'{q.numerator}' if q >= 0 else f'({q.numerator})'
    return f'({q.numerator}/{q.denominator})' if q >= 0 else f'(-{-q.numerator}/{q.denominator})'
vec = lambda v: '!₂[' + ', '.join(fr(x) for x in v) + ']'
def data(P):
    planes = {}
    for a, b, c in itertools.combinations(P, 3):
        n = cr(sub(b, a), sub(c, a))
        if not any(n): continue
        d = dot(n, a); sd = [dot(n, p) - d for p in P]
        if all(x <= 0 for x in sd): pass
        elif all(x >= 0 for x in sd): n, d = tuple(-x for x in n), -d
        else: continue
        g = max(abs(x) for x in n); key = (tuple(x / g for x in n), d / g)
        planes[key] = frozenset(i for i, p in enumerate(P) if dot(key[0], p) == key[1])
    N = sorted(planes); I = [[i in planes[k] for k in N] for i in range(len(P))]
    return N, I
def fmt(Cn): return ''.join(str(Cn[k]) if Cn[k] < 10 else f'({Cn[k]})' for k in range(max(Cn), 2, -1))
EXPAND = ['todLow', 'pencilHalf', 'cell16Half', 'cell16Quarter', 'p4XVIIIcone', 'p4XIXcone', 'p4XXVIIcone', 'p4XXXIcone', 'q16cone',
          'wXXXIIcone', 'wXXXVIcone', 't13cone']
def spec(name, inner=False):
    """parent (name, corner strings, corner values, Lean term) and the cuts (sense, normal string, d string) of a piece"""
    b = body(name); used = [name]
    if inner: b = re.search(r"'' \((.*)\)$", b).group(1)
    ch = True
    while ch:
        ch = False
        for e in EXPAND:
            if re.search(r'\b' + e + r'\b', b): b = re.sub(r'\b' + e + r'\b', body(e), b); used.append(e); ch = True
    cuts = []
    for m in re.finditer(r'\{z \| (0 ≤ )?inner ℝ \((!₂\[[^\]]*\]) : Space\) z( ≤ ([^}]*))?\}', b):
        cuts.append(('ge', m.group(2), '0') if m.group(1) else ('le', m.group(2), m.group(4)))
    par = re.match(r'\(*(\w+)', b).group(1)
    if par == 'cell12':
        m = re.match(r'\(*cell12 (\(.*?\)|\S+) (\(.*?\)|\S+) (\(.*?\)|\S+) (\(.*?\)|\S+) (\(.*?\)|\S+)', b); args = list(m.groups())
        term = 'Octahedra.cell12 ' + ' '.join(args)
        if 'sqrt' in args[0]: args[0] = args[1] = '1'
        strs = []
        for p in pts_of(body('cell12')):
            for v, a in zip('abuwL', args): p = re.sub(r'\b' + v + r'\b', a, p)
            strs.append(p)
    else:
        strs = pts_of(body(par)); term = 'Octahedra.' + par
    vals = [tuple(ev(c) for c in p.split(',')) for p in strs]
    return par, strs, vals, term, cuts, used
def vertices(C):
    C = list(dict.fromkeys(C)); N, I = data(C)
    return [c for c, r in zip(C, I) if sum(r) >= 3]
def edges(P):
    N, I = data(P)
    return [(i, j) for i, j in itertools.combinations(range(len(P)), 2) if sum(1 for k in range(len(N)) if I[i][k] and I[j][k]) >= 2]
def conv3(x, U, idx):
    """x as a convex combination of at most three of the points U[k], k in idx: (k1, k2, k3, w1, w2, w3)"""
    for k in idx:
        if U[k] == x: return (k, k, k, R(1), R(0), R(0))
    for a, b in itertools.combinations(idx, 2):
        e = sub(U[b], U[a]); w = sub(x, U[a])
        if not any(cr(e, w)):
            s = dot(w, e) / dot(e, e)
            if 0 <= s <= 1: return (a, b, b, 1 - s, s, R(0))
    for a, b, c in itertools.combinations(idx, 3):
        e, f, w = sub(U[b], U[a]), sub(U[c], U[a]), sub(x, U[a]); n = cr(e, f)
        if not any(n) or dot(w, n) != 0: continue
        s = dot(cr(w, f), n) / dot(n, n); r = dot(cr(e, w), n) / dot(n, n)
        if s >= 0 and r >= 0 and s + r <= 1: return (a, b, c, 1 - s - r, s, r)
    raise AssertionError(('no certificate', x))
class Mod:
    def __init__(self, name): self.name, self.out, self.nd, self.steps, self.npairs = name, [], 0, {}, 0
    def W(self, s): self.out.append(s)
    def newdef(self, strs):
        self.nd += 1; nm = f'cv{self.name}_{self.nd}'
        self.W(f'noncomputable def {nm} : Fin {len(strs)} → Space := ![' + ', '.join('!₂[' + s + ']' for s in strs) + ']\n'); return nm
    def step(self, Vn, V, cut):
        """one cut of the hull of V (Lean name Vn); returns (name of U, U, name of the step theorem)"""
        key = (Vn, cut)
        if key in self.steps: return self.steps[key]
        sense, ns, ds = cut; n0 = tuple(ev(c) for c in ns[3:-1].split(',')); d = ev(ds)
        n = tuple(-x for x in n0) if sense == 'ge' else n0
        nL = f'(-({ns} : Space))' if sense == 'ge' else f'({ns} : Space)'
        f = [dot(n, v) for v in V]; below = [x <= d for x in f]
        E = edges(V); cross = {}
        for i, j in itertools.product(range(len(V)), repeat=2):
            if below[i] and not below[j]:
                t = (d - f[i]) / (f[j] - f[i]); cross[(i, j)] = (t, tuple((1 - t) * a + t * b for a, b in zip(V[i], V[j])))
        cand = [V[i] for i in range(len(V)) if below[i]] + sorted(cross[p][1] for p in cross if p in E or (p[1], p[0]) in E)
        U = vertices(cand)
        assert all(dot(n, u) <= d for u in U)
        Un = self.newdef([', '.join(fr(x) for x in u) for u in U]); nU = len(U)
        onp = [k for k in range(nU) if dot(n, U[k]) == d]
        sm = f'[{Vn}, {Un}, lin3_apply, lin3_neg]'
        vq = f'(by ext c; fin_cases c <;> norm_num [{Vn}, {Un}])'
        L = []
        for k, u in enumerate(U):
            src = next(((i, i, R(0)) for i in range(len(V)) if V[i] == u), None) or next((i, j, t) for (i, j), (t, x) in sorted(cross.items()) if x == u)
            i, j, t = src
            L.append(f'    · exact ⟨mem_hull_two {Vn} {i} {j} {fr(t)} (by norm_num) (by norm_num) {vq}, by norm_num {sm}⟩')
        hU = '\n'.join(L); L = []
        for i, v in enumerate(V):
            if not below[i]: L.append('    · intro h; exact absurd h (by decide)'); continue
            k1, k2, k3, w1, w2, w3 = conv3(v, U, range(nU))
            L.append(f'    · intro _; exact mem_hull_three {Un} {k1} {k2} {k3} {fr(w1)} {fr(w2)} {fr(w3)} (by norm_num) (by norm_num) (by norm_num) (by norm_num) {vq}')
        hK = '\n'.join(L); L = []
        for (i, j), (t, x) in sorted(cross.items()):
            k1, k2, k3, w1, w2, w3 = conv3(x, U, onp)
            L.append(f'    · exact cross_mem {Vn} {Un} {nL} {fr(d)} {i} {j} {k1} {k2} {k3} {fr(w1)} {fr(w2)} {fr(w3)} {fr(t)} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num {sm}) (by norm_num {sm}) {vq}')
        hC = '\n'.join(L); self.npairs += len(cross)
        bl = '![' + ', '.join('true' if b else 'false' for b in below) + ']'
        sn = f'cs{self.name}_{self.nd}'
        if sense == 'le':
            stmt = f'convexHull ℝ (Set.range {Vn}) ∩ {{z | inner ℝ ({ns} : Space) z ≤ {ds}}} = convexHull ℝ (Set.range {Un})'
            wrap = f'hull_cut_le {Vn} {Un} _ _'
        else:
            stmt = f'convexHull ℝ (Set.range {Vn}) ∩ {{z | 0 ≤ inner ℝ ({ns} : Space) z}} = convexHull ℝ (Set.range {Un})'
            wrap = f'hull_cut_ge {Vn} {Un} _'
        self.W(f'''set_option maxHeartbeats 8000000 in
/-- {len(V)} corners cut by `{ns} · z {'≥' if sense == 'ge' else '≤'} {ds}`: {nU} corners ({len(cross)} crossing segments) -/
theorem {sn} : {stmt} := by
  refine {wrap} (hull_cut {Vn} {Un} {nL} {fr(d)} {bl} ?_ ?_ ?_ ?_ ?_)
  · intro i; fin_cases i <;> norm_num {sm}
  · intro i; fin_cases i <;> norm_num {sm}
  · intro k; fin_cases k
{hU}
  · intro i; fin_cases i
{hK}
  · intro i j
    fin_cases i <;> fin_cases j <;> first | (intro hi _; exact absurd hi (by decide)) | (intro _ hj; exact absurd hj (by decide)) | (intro _ _)
{hC}
''')
        self.steps[key] = (Un, U, sn); return self.steps[key]
    def facedata(self, Vn, P, sym, E0, F0, nf0=8):
        N, I = data(P); nv, nf = len(P), len(N)
        assert all(sum(I[i]) >= 3 for i in range(nv)), (sym, 'a point is not a vertex')
        E = sum(1 for j, k in itertools.combinations(range(nf), 2) if sum(1 for i in range(nv) if I[i][j] and I[i][k]) >= 2)
        fs = Counter(sum(I[i][j] for i in range(nv)) for j in range(nf)); vs = Counter(sum(I[i]) for i in range(nv))
        form = f'{fmt(fs)}-{fmt(vs)}'
        assert nf == nf0 and nv - E + nf == 2, (sym, nf, E, form)
        assert E0 is None or (E == E0 and form == F0), (sym, nf, E, form, 'printed', E0, F0)
        fsl = [(k, fs[k]) for k in range(max(fs), 2, -1)]; vsl = [(k, vs[k]) for k in range(max(vs), 2, -1)]
        tri = []
        for j in range(nf):
            on = [i for i in range(nv) if I[i][j]]
            tri.append(next((a, b, c) for a, b, c in itertools.combinations(on, 3) if any(cr(sub(P[b], P[a]), sub(P[c], P[a])))))
        Ns = '![' + ', '.join(f'({vec(n)}, {fr(d)})' for n, d in N) + ']'
        Is = '![' + ', '.join('![' + ', '.join('true' if x else 'false' for x in r) + ']' for r in I) + ']'
        nz = [next(k for k in range(3) if n[k] != 0) for n, d in N]
        facet = [f'''    · refine ⟨{a}, {b}, {c}, rfl, rfl, rfl, ?_⟩
      rw [LinearIndependent.pair_iff]; intro s t h
      have h0 := congrArg (fun z : Space => z 0) h; have h1 := congrArg (fun z : Space => z 1) h
      have h2 := congrArg (fun z : Space => z 2) h
      norm_num [{Vn}] at h0 h1 h2
      constructor <;> linarith''' for a, b, c in tri]
        self.W(f'''set_option maxHeartbeats 8000000 in
/-- face data of the corner list of {sym}: {nv} corners, {nf} faces, {E} edges, formula {form} -/
theorem fdh{self.name}_{self.nd} : Octahedra.FaceData (convexHull ℝ (Set.range {Vn})) {nv} {nf} {E} {fsl} {vsl} := by
  refine ⟨{Vn}, {Ns}, {Is}, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := congrArg (fun z : Space => (z 0, z 1, z 2)) h; norm_num [{Vn}] at this)
  · intro i j
    fin_cases i <;> fin_cases j <;> rw [inner3] <;> norm_num [{Vn}]
  · intro i j
    fin_cases i <;> fin_cases j <;> rw [inner3] <;> norm_num [{Vn}]
  · intro j
    fin_cases j
''' + '\n'.join(f'    · exact ne_zero_of_coord {k} (by simp)' for k in nz) + '''
  · intro j
    fin_cases j
''' + '\n'.join(facet) + '''
  all_goals decide
''')
        return f'fdh{self.name}_{self.nd}', (nv, nf, E, fsl, vsl, form)
    def piece(self, name, sym, E0, F0, nf0=8, inner=False):
        par, strs, vals, term, cuts, used = spec(name, inner)
        key = ('parent', term)
        if key not in self.steps:
            Vn = self.newdef(strs)
            self.W(f'''theorem cp{self.name}_{self.nd} : {term} = convexHull ℝ (Set.range {Vn}) := by
  simp only [Octahedra.{par}, {Vn}, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
''' if 'sqrt' not in term else '')
            self.steps[key] = (Vn, vals, f'cp{self.name}_{self.nd}')
        Vn, V, pn = self.steps[key]; rws = [pn]
        for c in cuts:
            Vn, V, sn = self.step(Vn, V, c); rws.append(sn)
        fdn, summ = self.facedata(Vn, V, sym, E0, F0, nf0)
        lhs = (re.search(r"'' \((.*)\)$", body(name)).group(1)).replace('cell13', 'Octahedra.cell13').replace('t13cone', 'Octahedra.t13cone') if inner else f'Octahedra.{name}'
        unf = ', '.join(f'Octahedra.{u}' for u in used if not (inner and u == name))
        if 'sqrt' in term: return dict(name=name, sym=sym, Vn=Vn, V=V, rws=rws, fdn=fdn, summ=summ, unf=unf)
        self.W(f'''/-- {sym}: the cut is the hull of its {len(V)} corners -/
theorem cut_{name} : {lhs} = convexHull ℝ (Set.range {Vn}) := by
  simp only [{unf}, ← Set.inter_assoc]
  rw [{', '.join(rws)}]
''')
        if not inner:
            self.W(f'''/-- face data of {sym} -/
theorem fd_{name} : Octahedra.FaceData Octahedra.{name} {summ[0]} {summ[1]} {summ[2]} {summ[3]} {summ[4]} := by
  rw [cut_{name}]; exact {fdn}
''')
        return dict(name=name, sym=sym, Vn=Vn, V=V, rws=rws, fdn=fdn, summ=summ, unf=unf)
    def write(self, extra='', imp=''):
        txt = f'''module

public import GoldbergRevisited.P4CutCert
''' + imp + '''
@[expose] public section

/-!
# Part IV: corners and face data of cut pieces ({self.name})

Each piece is a cell cut by planes: its corner list is proved equal to the cut, one plane at a time (`hull_cut`), and its face
data (`Octahedra.FaceData`) follow. Generated by `scripts/gen_cutfaces.py`.
-/

namespace GoldbergRevisited

open Set

set_option linter.unusedSimpArgs false

''' + '\n'.join(self.out) + extra + '\nend GoldbergRevisited\n'
        open(f'GoldbergRevisited/P4CutF{self.name}.lean', 'w').write(txt)
        print(f'written GoldbergRevisited/P4CutF{self.name}.lean', txt.count('\n'), 'lines,', self.npairs, 'crossing segments')
# (module, [(Lean name, Goldberg's symbol, his edges, his formula)])
MODS = [('Tod', [('goldberg8X', '8-X', 16, '1052-109'), ('goldberg8XI', '8-XI', 15, '143-117')]),
        ('Pencil', [('goldberg8XII', '8-XII', 14, '44-44'), ('goldberg8XXXV', '8-XXXV', 13, '26-52')]),
        ('Bee', [('goldberg8VIII', '8-VIII', 16, '1052-28')]),
        ('C12a', [('goldberg8IXa', '8-IX', 18, '2060-(12)')]),
        ('Trap', [('goldberg8XX', '8-XX', 18, '2060-(12)')]),
        ('Sq', [('goldberg8XV', '8-XV', 17, '1232-1(10)'), ('goldberg8XVI', '8-XVI', 16, '1214-28'), ('goldberg8XVII', '8-XVII', 18, '1412-(12)')]),
        ('Sq2', [('goldberg8XIII', '8-XIII', 15, '143-36')]),
        ('C13', [('goldberg8XIV', '8-XIV', 16, '1052-28')]),
        ('TOa', [('goldberg8XVIII', '8-XVIII', 16, '1214-28')]), ('TOb', [('goldberg8XIX', '8-XIX', 18, '440-(12)')]),
        ('TOc', [('goldberg8XXVII', '8-XXVII', 17, '341-1(10)')]), ('TOd', [('goldberg8XXXI', '8-XXXI', 16, '161-28')]),
        ('S16h', [('goldberg8XXXIII', '8-XXXIII', 15, '224-36'), ('goldberg8XXXIV', '8-XXXIV', 14, '125-44')]),
        ('S16q', [('goldberg8XXXII', '8-XXXII', 15, '143-36'), ('goldberg7XXXVI', '7-XXXVI', None, None)])]
if __name__ == '__main__':
    only = sys.argv[1:]; summary = {}
    for mn, pcs in MODS:
        if only and mn not in only: continue
        M = Mod(mn); extra = ''
        for nm, sym, E0, F0 in pcs:
            r = M.piece(nm, sym, E0, F0, nf0=7 if sym.startswith('7') else 8, inner=(nm == 'goldberg8XIV'))
            summary[nm] = [sym] + list(r['summ'][:5]); print(nm, r['summ'])
            if nm == 'goldberg8XIII': extra = open('scripts/cutfaces_xiii.txt').read().replace('@V0@', M.steps[next(k for k in M.steps if k[0] == 'parent')][0]).replace('@RWS@', ', '.join('← ' + x for x in reversed(r['rws'][1:]))).replace('@VS@', ', '.join('!₂[' + re.sub(r'\b[ab]\b', '(Real.sqrt 2)', x).replace('u', '1').replace('w', '1').replace('L', '0') + ']' for x in pts_of(body('cell12')))).replace('@VF@', r['Vn']).replace('@FDN@', r['fdn']).replace('@SUMM@', ' '.join(str(x) for x in r['summ'][:5]))
            if nm == 'goldberg8XIV': extra = open('scripts/cutfaces_xiv.txt').read().replace('@FDN@', r['fdn']).replace('@SUMM@', ' '.join(str(x) for x in r['summ'][:5]))
        M.write(extra, 'public import GoldbergRevisited.P4Images\n' if mn == 'Sq2' else '')
    if not only: json.dump(summary, open('scripts/cutfaces_summary.json', 'w'))
    print('FINAL ok')
