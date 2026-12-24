"""Part IV (24 Dec 2026): the joins 8-XXII (n = 6) and 8-XXIII (n = 3), and with a prism of height d over the quadrilateral inserted
8-XXII-1 and 8-XXIII-1 (third argument 1), for EVERY pinwheel parameter 0 < f < 1/2 and EVERY pair of heights H1, H2 > 0 (and d > 0),
by the symbolic route (pfam.py), in the triangular frame (u, v, z) -> (u + v/2, sqrt3/2 v, z), where all data are rational. The join
is the hull of Part III's pinwheel piece 7-XXVIII (n = 6) or 7-XXIX (n = 3) of height 2 H1 (quadrilateral on top) and the mirrored
piece of height 2 H2 above it (gen_coljoins_lean.py, now with symbolic f and heights); its corners are affine in (f, H1, H2, d).
Checked symbolically here: the hull's corners are the same 8 (10) points for every member, every other point satisfies every face
inequality (certified on the box). Tiling: the motions and lattice of the one-member search of gen_coljoins_lean.py with symbolic
heights: the n turns about the axis, their compositions with the mirror-and-flip g moved up by 2 H2 + 2 d, and for n = 3 also the
half-turn about the vertical axis through (-1/2, 0); lattice (3, 0, 0), (1, 1, 0), (0, 0, 2 H1 + 2 H2 + 2 d).
Usage: gen_pjoin22.py n [1] [outdir]. With Claude (Anthropic)."""
import sys, itertools
import sympy as sp
import pfam
n = int(sys.argv[1]); INS = len(sys.argv) > 2 and sys.argv[2] == '1'
f, H1, H2, d = sp.symbols('f H1 H2 d')
TT = d if INS else 0
MREF = [[1, 1], [0, -1]]; R60 = [[0, -1], [1, 1]]
m2 = lambda A, B: [[sum(A[i][l] * B[l][j] for l in range(2)) for j in range(2)] for i in range(2)]
ap2 = lambda A, p: (A[0][0] * p[0] + A[0][1] * p[1], A[1][0] * p[0] + A[1][1] * p[1])
def pw(A, k):
    M = [[1, 0], [0, 1]]
    for _ in range(k): M = m2(M, A)
    return M
def pin(n):
    c = (1, 0); c1 = (0, 1) if n == 6 else (-1, 1); cm = ap2(MREF, c1)
    lin = lambda p, q: tuple(sp.expand(x + f * (y - x)) for x, y in zip(p, q))
    q1 = lin(c, c1); X = lin(cm, c); q2 = lin(c, cm)
    return [(*q1, -1), (*X, -1), (0, 0, 0), (1, 0, 0), (*q2, 1), (1, 0, -1), (0, 0, -1)]
mir = lambda p: ap2(MREF, (p[0], p[1]))
P = pin(n)
Lp = [(*mir(p), sp.expand(-p[2] * H1 - H1)) for p in P]
Up = [(*mir(p), sp.expand(p[2] * H2 + H2 + TT)) for p in P]
pts = []
for v in Lp + Up:
    v = tuple(sp.expand(x) for x in v)
    if v not in pts: pts.append(v)
params = [('f', 0, sp.Rational(1, 2)), ('H1', 0, None), ('H2', 0, None)] + ([('d', 0, None)] if INS else [])
probe = pfam.Fam('probe', params, pts, [([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [0, 0, 0])], [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
def facets(Pp):
    out = []
    for a, b, c in itertools.combinations(range(len(Pp)), 3):
        pl = probe.plane(Pp[a], Pp[b], Pp[c])
        if pl is None: continue
        N, dd = pl
        for sg in (1, -1):
            Ns = tuple(sp.expand(sg * x) for x in N); ds = sp.expand(sg * dd)
            if all(probe.ev(probe.dot(Ns, v) - ds, k) <= 0 for v in Pp for k in range(3)):
                if probe.side(Ns, ds, Pp, 1) is not None and not any((Ns, ds) == o for o in out): out.append((Ns, ds))
    return out
FA = facets(pts)
def is_corner(i):
    on = [(N, dd) for N, dd in FA if sp.expand(probe.dot(N, pts[i]) - dd) == 0]
    for a, b, c in itertools.combinations(on, 3):
        M = sp.Matrix([list(a[0]), list(b[0]), list(c[0])]).subs(probe.S[0])
        if M.det() != 0: return True
    return False
corners = [v for i, v in enumerate(pts) if is_corner(i)]
others = [v for v in pts if v not in corners]
for v in others:
    assert all(probe.cert(dd - probe.dot(N, v)) is not None for N, dd in FA), ('a point is outside the hull of the corners', v)
print('join corners', len(corners), 'of', len(pts), '; faces', len(FA), '; every other point inside, certified', flush=True)
assert len(corners) == (10 if INS else 8) and len(FA) == 8
lift = lambda A, zs=1: [[A[0][0], A[0][1], 0], [A[1][0], A[1][1], 0], [0, 0, zs]]
mul = lambda A, B: [[sum(A[i][l] * B[l][j] for l in range(3)) for j in range(3)] for i in range(3)]
def comp(g, h): (A, a), (B, b) = g, h; return (mul(A, B), [sp.expand(sum(A[i][l] * b[l] for l in range(3)) + a[i]) for i in range(3)])
ROT = [(lift(pw(R60, (6 // n) * k)), [0, 0, 0]) for k in range(n)]
g1 = (lift(MREF, -1), [0, 0, 2 * H2 + 2 * TT])
mots = ROT + [comp(g1, x) for x in ROT]
if n == 3:
    g2 = (lift(pw(R60, 3)), [-1, 0, 0])
    mots = mots + [comp(g2, x) for x in ROT] + [comp(g2, comp(g1, x)) for x in ROT]
num = '22' if n == 6 else '23'
pre = 'j' + num + ('if' if INS else 'f')
lab = ('8-XXII' if n == 6 else '8-XXIII') + ('-1' if INS else '')
par = '7-XXVIII' if n == 6 else '7-XXIX'
F = pfam.Fam(pre, params, corners, mots, [(3, 0, 0), (1, 1, 0), (0, 0, 2 * H1 + 2 * H2 + 2 * TT)], frame='hex',
             title=f'the join {lab} for every pinwheel parameter 0 < f < 1/2 and heights H1, H2 > 0' + (', d > 0' if INS else ''))
# for n = 3 the face that separates some near pairs changes at f = 1/3; a vertical plane with a constant normal separates them
# for every f (normals: the six images of (1, 1, 0) and of (1, 0, 0) under the hexagonal point group of the frame)
F.extra_normals = [(1, 1, 0), (1, 0, 0), (0, 1, 0), (1, -1, 0), (2, 1, 0), (1, 2, 0), (1, -2, 0), (2, -1, 0)]
body = F.emit()
print('near pairs separated by a constant-normal plane instead of a face plane:', getattr(F, 'nextra', 0))
hdr = f'''module

public import GoldbergRevisited.P4Images

@[expose] public section

/-!
# Goldberg's {lab} fills space for every member

The join of Part III's {par} piece (pinwheel parameter `0 < f < 1/2`, height `2 H₁`, quadrilateral on top) with the mirrored piece
of height `2 H₂` above it{' (a prism of height `d` over the quadrilateral between)' if INS else ''}, for every `f`, `H₁, H₂ > 0`{', `d > 0`' if INS else ''}, in the triangular frame. Its
corners are affine in the parameters; every inequality of the tiling certificate is a polynomial in them, certified on the box
(generated by `scripts/gen_pjoin22.py` with `scripts/pfam.py` of the Part IV study). The motions are turns about the column axis
and their compositions with a mirror that reverses the axis, so every image under `diag(a, a, c)` fills space too.
-/

namespace GoldbergRevisited

open Set MeasureTheory
open scoped Pointwise

'''
NM = len(mots); PA = F.pargs(); HN = F.hypn(); HY = F.hyps()
lst = ', '.join(f'isoR {pre}RM{q} {pre}RM{q}_ortho (dE ha hc ({pre}R{q} {PA} 0))' for q in range(NM))
cases = '\n'.join(f'  · exact isoR_conj _ {pre}RM{q} {pre}RM{q}_ortho _ z (fun w => by ext i; fin_cases i <;> simp [matL_apply, {pre}RM{q}, dE_apply] <;> ring)' for q in range(NM))
tail = f'''
/-- **{lab}: every image under `diag(a, a, c)` of every member fills space** -/
theorem {pre}_image {F.pbind()} {HY} {{a c : ℝ}} (ha : a ≠ 0) (hc : c ≠ 0) :
    FillsSpace (dE ha hc '' (hexF '' {pre}Prism {PA})) := by
  refine fillsSpace_image_of_conj ({pre}RFam {PA}) ![{lst}]
    (fun i => hexF ({pre}B {PA} i)) (dE ha hc) ({pre}_isTiling {PA} {HN}) ?_
  intro j z
  fin_cases j
{cases}
'''
txt = hdr + body + tail + '\nend GoldbergRevisited\n'
fn = (sys.argv[3] + '/' if len(sys.argv) > 3 else '') + f'P4Join{num}{"i" if INS else ""}Fam.lean'
open(fn, 'w').write(txt)
print('written', fn, txt.count('\n'), 'lines')
print(f'FINAL ok ({lab} family module written; every inequality certified on the box)' if 'sorry' not in txt else 'FINAL FAIL')
