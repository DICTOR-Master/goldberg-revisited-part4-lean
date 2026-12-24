"""Part IV (24 Dec 2026): the compared theorem goldbergFam_faces (statement and proof) from scripts/famfaces_summary.json, written by
gen_famfaces.py: the face data of every member, and of every invertible linear image, of the families whose kinds of face do not
change with the parameters, as one conjunction (twenty-one families). With Claude (Anthropic)."""
import json
J = '(f H1 H2 : ℝ)', ['0 < f', 'f < 1 / 2', '0 < H1', '0 < H2'], 'f H1 H2'
Jd = '(f H1 H2 d : ℝ)', ['0 < f', 'f < 1 / 2', '0 < H1', '0 < H2', '0 < d'], 'f H1 H2 d'
PL = '{z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}'
# (key in the summary, binders, hypotheses, arguments, the set)
FAM = [('hexPrism', '(V : Fin 6 → ℝ × ℝ) (H : ℝ)', ['0 < H', 'ConvexPos6 V'], 'V H', 'hexPrism V H'),
       ('hexGableFam', '(p q e1 e2 : ℝ)', ['0 < p', 'p < 1', '0 < q', 'q < 1', '0 < e1', '0 < e2'], 'p q e1 e2', 'hexGableFam p q e1 e2'),
       ('col1', '(c t : ℝ)', ['0 < c', '0 ≤ t', 't < 2'], 'c t', 'goldberg8I1fam c t'),
       ('col2', '(c t : ℝ)', ['0 < c', '0 ≤ t', 't < 8 / 3'], 'c t', 'goldberg8I2fam c t'),
       ('gableFam', '(e1 e2 : ℝ)', ['0 < e1', '0 < e2'], 'e1 e2', 'gableFam e1 e2'),
       ('fusedFam', '(p q s : ℝ)', ['0 < p', 'p < 1', '0 < q', 'q < 1', '0 < s'], 'p q s', 'fusedFam p q s'),
       ('bee', '(r : ℝ)', ['0 < r', 'r < 1'], 'r', 'beeFam r ∩ beeHalf'),
       ('c12', '(a b u w L : ℝ)', ['0 < a', '0 < b', '0 < u', '0 < w', '0 < L'], 'a b u w L', 'goldberg8IX a b u w L'),
       ('c12a', '(p1 q1 p2 q2 : ℝ)', ['0 < p1', '0 < q1', '0 < p2', '0 < q2'], 'p1 q1 p2 q2', 'cell12aFam p1 q1 p2 q2 ∩ ' + PL),
       ('c13', '(h : ℝ)', ['1 < h'], 'h', 'cell13Fam h ∩ t13cone'),
       ('trap', '(c L : ℝ)', ['1 < c', 'c < 2', '0 < L'], 'c L', 'trap12VFam c L ∩ ' + PL),
       ('join21Fam',) + J + ('join21Fam f H1 H2',), ('join21iFam',) + Jd + ('join21iFam f H1 H2 d',),
       ('join22Fam',) + J + ('join22Fam f H1 H2',), ('join22iFam',) + Jd + ('join22iFam f H1 H2 d',),
       ('join23Fam',) + J + ('join23Fam f H1 H2',), ('join23iFam',) + Jd + ('join23iFam f H1 H2 d',)]
SL = '(f H h : ℝ)', ['0 < f', 'f < 1 / 2', '0 < h', 'h < H'], 'f H h'
# the slices of the pinwheel pieces, proved with the linear map inside (fdi_ theorems): the slab |z| ≤ h, and the hexagonal cut on the
# curve h (2 - 3 f) = H where it has the eight faces of 8-XXVII-0
FAMI = [('s4',) + SL + ('goldberg8XXIV f H h',), ('s6',) + SL + ('goldberg8XXV f H h',), ('s3',) + SL + ('goldberg8XXVI f H h',),
        ('s27', '(f H h : ℝ)', ['0 < f', 'f < 1 / 3', '0 < h', 'h * (2 - 3 * f) = H'], 'f H h', 'goldberg8XXVII0 f H h')]
MODULES = ['P4FamFaces', 'P4FamCutBee', 'P4FamCutC12a', 'P4FamCutC12', 'P4FamCutTrap', 'P4FamCutC13', 'P4FamSlice4', 'P4FamSlice6', 'P4FamSlice3', 'P4FamSlice27']
def entry():
    s = json.load(open('scripts/famfaces_summary.json')); assert sorted(s) == sorted(k[0] for k in FAM + FAMI), sorted(s)
    f = lambda L: '[' + ', '.join(f'({a}, {b})' for a, b in L) + ']'
    cj, pf = [], []
    for key, bind, hyps, args, st in FAM + FAMI:
        v = s[key]
        cj.append(f"(∀ {bind}, " + ' → '.join(hyps) + f" → ∀ A : Space ≃L[ℝ] Space, FaceData (A '' ({st})) {v[1]} {v[2]} {v[3]} {f(v[4])} {f(v[5])})")
        hs = ' '.join(f'h{i}' for i in range(len(hyps)))
        pf.append(f'fun {args} {hs} A => faceData_image (_root_.GoldbergRevisited.fdf_{key} {args} {hs}) A' if (key, bind, hyps, args, st) in FAM else
                  f'fun {args} {hs} A => _root_.GoldbergRevisited.fdi_{key} {args} {hs} A')
    g = [cj[0:6], cj[6:11], cj[11:17], cj[17:21]]
    return ' ∧\n    '.join(' ∧ '.join(x) for x in g), 'exact ⟨' + ', '.join(pf) + '⟩'
if __name__ == '__main__':
    st, pr = entry()
    print('module\n\n' + '\n'.join(f'public import GoldbergRevisited.{m}' for m in MODULES) + '\n\nnamespace GoldbergRevisited\n\nnamespace Octahedra\n\nopen Set\n\n'
          f'theorem goldbergFam_faces :\n    {st} := by\n  {pr}\n\nend Octahedra\n\nend GoldbergRevisited\n#print axioms GoldbergRevisited.Octahedra.goldbergFam_faces')
