# mkgen52.py: gen52.py (Lean tree for cell (5,2), band E = 4, NEED = 29, K4D9W52.T*) from w61d9/gen61.py by checked
# substitutions: Fin 6 -> Fin 5, W60Closes -> K4D10V.W50Closes, W61H -> W52H, K4D9S -> K4D9Y, root w6_ -> w5_ (native).
s = open('../w61d9/gen61.py').read()
def sub(a, b, n=None):
    global s
    c = s.count(a)
    assert c > 0 and (n is None or c == n), (a, c, n); s = s.replace(a, b)
sub('combinations(range(6), 2)', 'combinations(range(5), 2)', 1)
sub("'lean_probe', 'src', 'K4D9S'", "'lean_probe', 'src', 'K4D9Y'", 1)
sub('NS = "K4D9S"; ROOT = "w6_"', 'NS = "K4D9Y"; ROOT = "w5_"', 1)
sub('Fin 6', 'Fin 5')
sub('W60Closes', 'W50Closes')
sub('W61H', 'W52H')
sub('K4D9S', 'K4D9Y')
sub('open KGen K4D10X', 'open KGen K4D10V')
sub('h1, h20, h21, h22, h23, h24, h25, o0, o1, o2, o3, o4⟩', 'h1, h20, h21, h22, h23, h24, o0, o1, o2, o3⟩', 1)
sub("'tree61.pkl'", "'tree52.pkl'", 1)
sub('(6,1) E ≤ 1', '(5,2) E = 4')
sub('w61d9/gen61.py', 'w52d9/gen52.py')
sub(r'(w\w+_[gf]*) H', r'(w\w+_[gf]*) H', 1)
open('gen52.py', 'w').write(s); print('ok')
