# Emit a CH(n) certificate tree (cert_chord_n.json) for one L as a Lean instruction list (native, Neon review pending).
import json, sys
n=int(sys.argv[1]); L=sys.argv[2]; name=sys.argv[3]
d=json.load(open(f'cert_chord_{n}.json')); t=d['trees'][L]
out=[]
def go(nd):
    for v,w,c in nd['f']:
        assert c[0]==v and c[1]==w
        out.append('.f ['+','.join(map(str,c))+']')
    if 'deg' in nd: out.append(f'.l {nd["deg"]}')
    else:
        out.append(f'.b {nd["br"]}')
        for w,ch in nd['ch']: go(ch)
go(t)
print(f'''import K4D10S.ChordCheck
set_option Elab.async false
set_option maxRecDepth 100000
namespace K4D10S.Chord
open Ins
def {name}_cert : List Ins := [{", ".join(out)}]
theorem {name}_ok : check {n} {L} {name}_cert = true := by decide +kernel
end K4D10S.Chord''')
print(len(out),file=sys.stderr)
