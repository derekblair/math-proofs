"""Rewrite the `intro; rw at; simp at; rcases (176 rfl) ; · exact X_i` dispatch of the D10/G (or D9/G) step modules into
`rw [subsN_eq]; refine List.forall_mem_cons.2 ⟨X_i, ?_⟩ ...; exact List.forall_mem_nil _` (rcases was ~95% of the module time,
75.8 s per parent under the profiler). Certificates X_i unchanged. Native, Neon review pending. Usage: refine.py FILE..."""
import sys, re
for p in sys.argv[1:]:
    s = open(p).read()
    out = []; lines = s.split('\n'); i = 0; n = 0
    while i < len(lines):
        l = lines[i]
        if l == '  intro Nb hNb' and lines[i+1].startswith('  rw [subs') and lines[i+1].endswith('_eq] at hNb'):
            eq = lines[i+1][len('  rw ['):-len('] at hNb')]
            assert lines[i+2].startswith('  simp only [List.mem_cons') and lines[i+3].startswith('  rcases hNb with')
            k = lines[i+3].count('rfl'); j = i + 4; xs = []
            while j < len(lines) and lines[j].startswith('  · exact '):
                xs.append(lines[j][len('  · exact '):]); j += 1
            assert len(xs) == k, (p, len(xs), k)
            out.append('  rw [%s]' % eq)
            out += ['  refine List.forall_mem_cons.2 ⟨%s, ?_⟩' % x for x in xs]
            out.append('  exact List.forall_mem_nil _')
            i = j; n += 1
        else:
            out.append(l); i += 1
    open(p, 'w').write('\n'.join(out))
    print(p, n)
