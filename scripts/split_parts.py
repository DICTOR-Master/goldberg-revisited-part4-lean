"""Part IV (24 Dec 2026): split a generated family module into parts of at most MAX lines (default 4200), cut before a
`set_option maxHeartbeats` line that precedes a theorem: `<M>P1`, `<M>P2`, ... (each importing the one before) and `<M>` (the rest).
Usage: split_parts.py Module [MAX]. With Claude (Anthropic)."""
import sys
m = sys.argv[1]; MAX = int(sys.argv[2]) if len(sys.argv) > 2 else 4200
s = open(m + '.lean').read().split('\n')
sec = next(i for i, l in enumerate(s) if l.startswith('section '))
secname = s[sec].split()[1]
head = s[:sec]
imp = next(i for i, l in enumerate(head) if l.startswith('public import'))
cuts = [i for i in range(sec + 1, len(s)) if s[i].startswith('set_option maxHeartbeats') and s[i + 1].startswith('theorem')]
parts = []; start = sec + 1
while len(s) - start > MAX:
    c = max(i for i in cuts if start < i <= start + MAX)
    parts.append((start, c)); start = c
names = [f'{m}P{k + 1}' for k in range(len(parts))] + [m]
sizes = []
for k, nm in enumerate(names):
    a, b = parts[k] if k < len(parts) else (start, len(s))
    hd = head if k == 0 else head[:imp] + [f'public import GoldbergRevisited.{names[k - 1]}'] + [l for l in head[imp:] if not l.startswith('public import')]
    body = [f'section {secname}', ''] + s[a:b]
    if k < len(parts): body += [f'end {secname}', '', 'end GoldbergRevisited', '']
    open(nm + '.lean', 'w').write('\n'.join(hd + body)); sizes.append(len(hd + body)); print(nm, len(hd + body))
print('FINAL ok' if max(sizes) < 10000 else 'FINAL FAIL')
