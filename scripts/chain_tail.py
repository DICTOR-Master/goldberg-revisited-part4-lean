# Goldberg Revisited Part IV (24 Dec 2026): lane imports for the modules added after scripts/chain_all.py was last run.
# The parts of the 8-XXII and 8-XXIII families (7-9 GB each) and the modules of the hexagon families and of the cut lemma are built one at a time
# after every module of the heavy lane: each imports the one before it, and the first imports a module whose import closure
# holds the whole heavy lane. The lane imports of the earlier modules are left as they are. Imports only: no statement or
# proof changes. Idempotent. Usage: python3 scripts/chain_tail.py
import os, re
lib = 'GoldbergRevisited'; TAG = '-- lane import (scripts/chain_tail.py)'
HEAVY = re.search(r'^HEAVY = (\[.*?\])\n', open('scripts/chain_all.py').read(), re.S | re.M).group(1)
HEAVY = eval(HEAVY)
TAIL = [f'P4Join{k}Fam{p}' for k, n in (('22', 4), ('22i', 4), ('23', 4), ('23i', 5)) for p in [f'P{i}' for i in range(1, n + 1)] + ['']]
TAIL += ['P4HexGableFam', 'P4HexChart', 'P4Hex2Fam', 'P4Hex3Fam', 'P4HexGableHalf', 'P4HexHalfFam', 'P4Hex2Incl', 'P4CutHull']
TAIL += ['P4CutCert'] + ['P4CutF' + m for m in ['Tod', 'Pencil', 'Bee', 'C12a', 'Trap', 'Sq', 'Sq2', 'C13', 'TOa', 'TOb', 'TOc', 'TOd', 'S16h', 'S16q']]
TAIL += ['P4FamCert', 'P4FamFaces', 'P4FamCutBee', 'P4FamCutC12a', 'P4FamCutC12', 'P4FamCutTrap', 'P4FamCutC13', 'P4FamSlice4', 'P4FamSlice6', 'P4FamSlice3', 'P4FamSlice27']
mods = sorted(f[:-5] for f in os.listdir(lib) if f.endswith('.lean'))
src = {m: open(os.path.join(lib, m + '.lean')).read() for m in mods}
for m in TAIL: src[m] = re.sub(r'\npublic import [^\n]+  ' + re.escape(TAG), '', src[m])
deps = {m: set(re.findall(rf'^(?:public )?import {lib}\.(\w+)', src[m], re.M)) & set(mods) for m in mods}
def closure(m, memo):
    if m not in memo:
        c = {m}
        for d in sorted(deps[m]): c |= closure(d, memo)
        memo[m] = c
    return memo[m]
memo = {}
old = [m for m in mods if m not in TAIL]
assert not any(t in closure(m, memo) for m in old for t in TAIL), 'an earlier module imports a new one'
anchors = [h for h in HEAVY if all(x in closure(h, memo) for x in HEAVY)]
assert anchors, 'no module of the heavy lane has the whole lane in its import closure'
prev = anchors[0]; added = 0
for b in TAIL:
    if prev not in closure(b, {}):
        lines = src[b].split('\n'); i = max(j for j, l in enumerate(lines) if re.match(r'(public )?import ', l))
        lines.insert(i + 1, f'public import {lib}.{prev}  {TAG}'); src[b] = '\n'.join(lines); added += 1
        deps[b] = deps[b] | {prev}
    prev = b
CLASH = [('P4Bee', 'Hepta7XIII'), ('P4Bee', 'Hepta7XIIIT'), ('HeptaHalf', 'HexaClam'), ('Hepta7XIV', 'HexaCube')]
memo = {}
bad = [(m, x, y) for m in TAIL for x, y in CLASH if x in closure(m, memo) and y in closure(m, memo)]
assert not bad, ('a lane import brings clashing modules together', bad[:5])
for a, b in zip(TAIL, TAIL[1:]): assert a in closure(b, memo)
for m in TAIL: open(os.path.join(lib, m + '.lean'), 'w').write(src[m])
print('anchor', prev if not TAIL else anchors[0], '; tail of', len(TAIL), 'modules; lane imports added', added)
