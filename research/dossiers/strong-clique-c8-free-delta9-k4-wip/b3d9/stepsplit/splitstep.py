"""Split K4D9B.Step{9,10} (one interval_cases over all bank parents, 1785 MiB) into StepNC (cut list), StepN.P<i>
(ranges of B parents, private imports of only the G modules they use) and StepN (omega dispatch). Same public theorem
`K4D9B.St.stepN`. Native, Neon review pending."""
import sys, re, os
SRC, N, B = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
p = os.path.join(SRC, 'K4D9B', 'Step%d.lean' % N)
s = open(p).read()
open(p + '.orig', 'w').write(s) if not os.path.exists(p + '.orig') else None
s = open(p + '.orig').read()
pub = [l for l in s.splitlines() if l.startswith('public import')]
cutdef = re.search(r'(/-- [^\n]*-/\n)?def cut%d : List Nat := \[[^\]]*\]' % N, s).group(0)
m = re.search(r'theorem step%d \(k : Nat\) \(hk : k < (\d+)\) \(hv : k ∉ cut%d\) :\n(.*?) := by\n  interval_cases k\n' % (N, N), s, re.S)
tot, stmt = int(m.group(1)), m.group(2)
cases = re.findall(r'^  · exact (.*)$', s, re.M)
assert len(cases) == tot, (len(cases), tot)
hdr = 'module\n\n'
def w(name, body): open(os.path.join(SRC, 'K4D9B', name.replace('K4D9B.', '').replace('.', '/') + '.lean'), 'w').write(body)
os.makedirs(os.path.join(SRC, 'K4D9B', 'Step%d' % N), exist_ok=True)
w('K4D9B.Step%d.C' % N, hdr + '\n'.join(pub) + '\n\n/-! K4D9B.Step%d.C — the SC-cut bank indices (split from Step%d by b3d9/stepsplit/splitstep.py). -/\n\n@[expose] public section\nnamespace K4D9B.St\n\n%s\n\nend K4D9B.St\nend\n' % (N, N, cutdef))
mods = ['K4D9B.Step%d.C' % N]
parts = []
for i, lo in enumerate(range(0, tot, B)):
    hi = min(tot, lo + B)
    cs = cases[lo:hi]
    gm = sorted({re.match(r'(K4D9B\.D%d\.G\d+)\.g\d+' % N, c).group(1) for c in cs if not c.startswith('absurd')}, key=lambda x: int(x.rsplit('G', 1)[1]))
    b = hdr + 'public import K4D9B.Step%d.C\n' % N + ''.join('import %s\n' % g for g in gm)
    b += '\n/-! K4D9B.Step%d.P%d — `step%d` for parents %d ≤ k < %d (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/\n\n@[expose] public section\nnamespace K4D9B.St\nopen K4D9B\n\n' % (N, i, N, lo, hi)
    b += 'theorem step%d_p%d (k : Nat) (h0 : %d ≤ k) (hk : k < %d) (hv : k ∉ cut%d) :\n%s := by\n  interval_cases k\n' % (N, i, lo, hi, N, stmt)
    b += ''.join('  · exact %s\n' % c for c in cs)
    b += '\nend K4D9B.St\nend\n'
    w('K4D9B.Step%d.P%d' % (N, i), b); mods.append('K4D9B.Step%d.P%d' % (N, i)); parts.append((i, lo, hi))
b = hdr + ''.join('public import K4D9B.Step%d.P%d\n' % (N, i) for i, _, _ in parts)
b += '\n/-! K4D9B.Step%d — dispatch of `step%d` over the range modules Step%d.P* (split by b3d9/stepsplit/splitstep.py; native, Neon review pending). -/\n\n@[expose] public section\nnamespace K4D9B.St\nopen K4D9B\n\n' % (N, N, N)
b += 'theorem step%d (k : Nat) (hk : k < %d) (hv : k ∉ cut%d) :\n%s := by\n' % (N, tot, N, stmt)
for i, lo, hi in parts[:-1]:
    b += '  by_cases h%d : k < %d\n  · exact step%d_p%d k (by omega) h%d hv\n' % (i, hi, N, i, i)
i, lo, hi = parts[-1]
b += '  exact step%d_p%d k (by omega) hk hv\n' % (N, i)
b += '\nend K4D9B.St\nend\n'
open(p, 'w').write(b); mods.append('K4D9B.Step%d' % N)
print('\n'.join(mods))
