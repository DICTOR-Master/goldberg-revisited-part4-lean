"""Part IV (24 Dec 2026): the compared theorem goldbergCut_faces (statement and proof) from scripts/cutfaces_summary.json, written by
gen_cutfaces.py: the face data of the twenty pieces given as cuts of a cell, as one statement over a list. With Claude (Anthropic)."""
import json
ORDER = ['goldberg8VIII', 'goldberg8IXa', 'goldberg8X', 'goldberg8XI', 'goldberg8XII', 'goldberg8XIII', 'goldberg8XIV', 'goldberg8XV',
         'goldberg8XVI', 'goldberg8XVII', 'goldberg8XVIII', 'goldberg8XIX', 'goldberg8XX', 'goldberg8XXVII', 'goldberg8XXXI',
         'goldberg8XXXII', 'goldberg8XXXIII', 'goldberg8XXXIV', 'goldberg8XXXV', 'goldberg7XXXVI']
MODULES = ['Tod', 'Pencil', 'Bee', 'C12a', 'Trap', 'Sq', 'Sq2', 'C13', 'TOa', 'TOb', 'TOc', 'TOd', 'S16h', 'S16q']
def entry():
    s = json.load(open('scripts/cutfaces_summary.json')); assert sorted(s) == sorted(ORDER)
    f = lambda L: '[' + ', '.join(f'({a}, {b})' for a, b in L) + ']'
    items = ', '.join(f'({n}, {s[n][1]}, {s[n][2]}, {s[n][3]}, {f(s[n][4])}, {f(s[n][5])})' for n in ORDER)
    stmt = (f'∀ q ∈ ([{items}] : List (Set Space × ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))), '
            'FaceData q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2')
    proof = ('intro q hq\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq\n  rcases hq with ' + ' | '.join(['rfl'] * len(ORDER))
             + '\n  exacts [' + ', '.join(f'_root_.GoldbergRevisited.fd_{n}' for n in ORDER) + ']')
    return stmt, proof
if __name__ == '__main__':
    st, pr = entry()
    print('module\n\n' + '\n'.join(f'public import GoldbergRevisited.P4CutF{m}' for m in MODULES) + '\n\nnamespace GoldbergRevisited\n\nnamespace Octahedra\n\nopen Set\n\n'
          f'theorem goldbergCut_faces : {st} := by\n  {pr}\n\nend Octahedra\n\nend GoldbergRevisited\n#print axioms GoldbergRevisited.Octahedra.goldbergCut_faces')
