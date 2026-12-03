# cert_chord_n.json (one L) -> Lean binary certificate for K4D10S.CS.chk (native, Neon review pending).
# n-ary branch (v; w1..wk) becomes split v w1 C1 (split v w2 C2 (... split v wk Ck (deg v))).
import json, sys
n=int(sys.argv[1]); L=sys.argv[2]; name=sys.argv[3]
t=json.load(open(f'cert_chord_{n}.json'))['trees'][L]
cnt=[0]
def go(nd):
    s=''
    pre=[]
    for v,w,c in nd['f']:
        pre.append('.forb ['+','.join(map(str,c))+'] (')
    if 'deg' in nd: core=f'.deg {nd["deg"]}'; cnt[0]+=1
    else:
        v=nd['br']; core=f'.deg {v}'; cnt[0]+=1
        for w,ch in reversed(nd['ch']):
            core=f'.split {v} {w} ({go(ch)}) ({core})'; cnt[0]+=1
    cnt[0]+=len(pre)
    return ''.join(pre)+core+')'*len(pre)
body=go(t)
print(f'''import K4D10S.ChordSound
set_option Elab.async false
set_option maxRecDepth 200000
namespace K4D10S.CS
def {name}_cert : T := {body}
theorem {name}_chk : chk {n} {name}_cert (cyc {L}) 0 = true := by decide +kernel
theorem {name} (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hloop : ∀ a, g a a = false)
    (hdeg : ∀ v, v < {n} → 4 ≤ ((List.range {n}).filter (g v)).length) (hfree : C8free {n} g)
    (hc : ∀ i, i < {L} → g i ((i + 1) % {L}) = true) : False :=
  ch_of_chk {n} {L} (by decide) (by decide) {name}_cert {name}_chk g hsym hloop hdeg hfree hc
end K4D10S.CS''')
print(cnt[0],file=sys.stderr)
