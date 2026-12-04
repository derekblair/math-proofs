#!/usr/bin/env python3
"""mknu.py NU : textual port of the K4D9P certificate/soundness layer (|U| = 4 hard-coded) to |U| = NU (K4D9U<NU>, core
namespace K4D9C<NU>) for the K4D9 NU-cells (DESIGN_NU K4D9U; per-NU copies instead of a parametric NU; native, Neon review
pending). Rules: List/Finset.range 4 -> NU, range 16 / < 16 / maskOf 16 -> 2^NU, popc 4 / maskOf 4 -> NU, uv / 4, uv % 4 -> NU,
`< 4` -> `< NU`, capU = 9 - (NU-1 - dF). Remaining 4-specific spots are hand patches (nu3/patch_<NU>/<File>.lean overrides)."""
import re, sys, os
NU = int(sys.argv[1]); L = 2 ** NU
SRC = '/workspace/research/STRC6/k4d9/lean_probe/src/K4D9P'
DST = '/workspace/research/STRC6/k4d9/lean_probe/src/K4D9U%d' % NU
PATCH = '/workspace/research/STRC6/k4d9/nu3/patch_%d' % NU
FILES = ['Check', 'Cert', 'PathSpec', 'Bits', 'TabSpec', 'UpSpec', 'CertX', 'WFB', 'CtxT', 'UPathG', 'UPathS', 'World', 'WF',
         'R1', 'W', 'Count', 'Sound', 'QH', 'R6B', 'R6', 'UCyc', 'Box', 'Aut']
if NU == 3: FILES.remove('UCyc')
if NU in (5, 6):   # (6,1) genU(6) / (5,2) genU(5): only the CertX soundness chain (no Box/Aut/UCyc/R6/WF; U-only cycles are handled by the K4D9S tree)
    FILES = ['UW', 'Check', 'Cert', 'PathSpec', 'Bits', 'TabSpec', 'UpSpec', 'CertX', 'CtxT', 'UPathG', 'UPathS', 'World', 'R1', 'W',
             'Count', 'Sound']
os.makedirs(DST, exist_ok=True)
def ors(var): return ' ∨ '.join('%s = %d' % (var, i) for i in range(NU))
def rfls(): return ' | '.join(['rfl'] * NU)
def fix(f, s):
    s = s.replace('(by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl', '(by omega : %s) with %s' % (ors('x'), rfls()))
    s = s.replace('maskOf_lt _ 4', 'maskOf_lt _ %d' % NU)
    if f == 'World':
        s = s.replace('S.length + dF F v = 3', 'S.length + dF F v = %d' % (NU - 1))
        s = s.replace('filter fun w => w != v).length = 3', 'filter fun w => w != v).length = %d' % (NU - 1))
        s = s.replace('have h4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega\n      rcases h4 with rfl | rfl | rfl | rfl',
                      'have h4 : %s := by omega\n      rcases h4 with %s' % (ors('v'), rfls()))
    if f == 'WF':
        s = '\n'.join(l for l in s.split('\n') if not re.match(r'theorem wf[A-Z]', l))
    if f == 'Aut':
        import itertools
        ps = [list(p) for p in itertools.permutations(range(NU))]
        i0 = s.index('def perms4'); i1 = s.index('theorem perms4_ok')
        s = s[:i0] + 'def perms4 : List (List Nat) :=\n  %s\n\n' % str(ps) + s[i1:]
    if f == 'Box' and NU == 3:
        s = s.replace('public import K4D9U3.UCyc\n', '')
        s = s.replace('''def boxVecs (c0 c1 c2 c3 need : Nat) : List (List Nat) :=
  (List.range (c0 + 1)).flatMap fun a => (List.range (c1 + 1)).flatMap fun b => (List.range (c2 + 1)).filterMap fun d =>
    if a + b + d ≤ need ∧ need - (a + b + d) ≤ c3 then some [a, b, d, need - (a + b + d)] else none''',
'''def boxVecs (c0 c1 c2 need : Nat) : List (List Nat) :=
  (List.range (c0 + 1)).flatMap fun a => (List.range (c1 + 1)).filterMap fun b =>
    if a + b ≤ need ∧ need - (a + b) ≤ c2 then some [a, b, need - (a + b)] else none''')
        i0 = s.index('theorem dom_box'); i1 = s.index('def nC')
        s = s[:i0] + '''theorem dom_box (n0 n1 n2 c0 c1 c2 need : Nat) (h0 : n0 ≤ c0) (h1 : n1 ≤ c1) (h2 : n2 ≤ c2)
    (hs : need ≤ n0 + n1 + n2) : ∃ m ∈ boxVecs c0 c1 c2 need,
      m.getD 0 0 ≤ n0 ∧ m.getD 1 0 ≤ n1 ∧ m.getD 2 0 ≤ n2 := by
  refine ⟨[min n0 need, min n1 (need - min n0 need), need - (min n0 need + min n1 (need - min n0 need))], ?_, ?_⟩
  · simp only [boxVecs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    refine ⟨min n0 need, by omega, min n1 (need - min n0 need), by omega, ?_⟩
    rw [if_pos (by omega)]
  · simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

''' + s[i1:]
        s = s.replace('big : need ≤ nC C uu 0 + nC C uu 1 + nC C uu 2 + nC C uu 3', 'big : need ≤ nC C uu 0 + nC C uu 1 + nC C uu 2')
        s = s.replace('(boxVecs (capU F 0) (capU F 1) (capU F 2) (capU F 3) need).all fun m => closesU F m || R.contains m',
                      '(boxVecs (capU F 0) (capU F 1) (capU F 2) need).all fun m => R.contains m')
        s = s.replace('''  obtain ⟨m, hmB, h0, h1, h2, h3⟩ := dom_box _ _ _ _ _ _ _ _ need (H.ncap 0 (by omega)) (H.ncap 1 (by omega))
    (H.ncap 2 (by omega)) (H.ncap 3 (by omega)) H.big''', '''  obtain ⟨m, hmB, h0, h1, h2⟩ := dom_box _ _ _ _ _ _ need (H.ncap 0 (by omega)) (H.ncap 1 (by omega))
    (H.ncap 2 (by omega)) H.big''')
        s = s.replace('''  have hcm := List.all_eq_true.1 hc m hmB
  rw [Bool.or_eq_true] at hcm
  rcases hcm with hU | hR'
  · exact closesU_sound HH.toU v0 hU
  · exact hR m (List.contains_iff_mem.1 hR') HH''', '''  have hcm := List.all_eq_true.1 hc m hmB
  exact hR m (List.contains_iff_mem.1 hcm) HH''')
        s = s.replace('if every box vector is U-cycle closed (closesU) or in the residual R', 'if every box vector is in the residual R (NU = 3: no U-only C8 exists, DESIGN_NU 1.3.4)')
    return s
for f in FILES:
    pp = os.path.join(PATCH, f + '.lean')
    if os.path.exists(pp):
        s = open(pp).read()
    else:
        s = open(os.path.join(SRC, f + '.lean')).read()
        s = re.sub(r'\bK4D9P\.', 'K4D9U%d.' % NU, s)
        s = re.sub(r'namespace K4D9P\b', 'namespace K4D9U%d' % NU, s)
        s = re.sub(r'end K4D9P\b', 'end K4D9U%d' % NU, s)
        s = re.sub(r'namespace K4D9C\b', 'namespace K4D9C%d' % NU, s)
        s = re.sub(r'end K4D9C\b', 'end K4D9C%d' % NU, s)
        s = re.sub(r'\bK4D9C\.', 'K4D9C%d.' % NU, s)
        s = re.sub(r'\bK4D9P\.(?![A-Z][A-Za-z0-9]*\b(?:\.|\s|$))', 'K4D9U%d.' % NU, s)
        s = re.sub(r'open ([^\n]*)', lambda m: 'open ' + re.sub(r'\bK4D9P\b', 'K4D9U%d' % NU, re.sub(r'\bK4D9C\b', 'K4D9C%d' % NU, m.group(1))), s)
        s = re.sub(r'\buv < 16\b', 'uv < %d' % (NU * NU), s)
        s = re.sub(r'(acc \+ 2 \^ uv else acc\) 0 =\s*maskOf) 16\b', r'\g<1> %d' % (NU * NU), s)
        s = re.sub(r'List\.range 16\)\.(foldl \(fun acc uv|all fun uv)', r'List.range %d).\1' % (NU * NU), s)  # uv = NU*u+v pairs
        s = re.sub(r'(List|Finset)\.range 16\b', r'\1.range %d' % L, s)
        s = re.sub(r'(List|Finset)\.range 4\b', r'\1.range %d' % NU, s)
        s = re.sub(r'maskOf 16\b', 'maskOf %d' % L, s)
        s = re.sub(r'maskOf 4\b', 'maskOf %d' % NU, s)
        s = re.sub(r'popc 4\b', 'popc %d' % NU, s)
        s = re.sub(r'(uv|p) / 4\b', r'\1 / %d' % NU, s)
        s = re.sub(r'(uv|p) % 4\b', r'\1 %% %d' % NU, s)
        s = re.sub(r'< 16\b', '< %d' % L, s)
        s = re.sub(r'< 4\b', '< %d' % NU, s)
        s = s.replace('9 - (3 - dF F x)', '9 - (%d - dF F x)' % (NU - 1))
        s = s.replace('native, Neon review pending', 'K4D9U%d copy by nu3/mknu.py; native, Neon review pending' % NU, 1)
        s = fix(f, s)
    open(os.path.join(DST, f + '.lean'), 'w').write(s)
print('wrote', len(FILES), 'files to', DST)
