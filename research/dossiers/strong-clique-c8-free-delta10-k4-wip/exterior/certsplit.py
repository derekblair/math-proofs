# Split a CH(n) certificate (one L) into Lean modules (native, Neon review pending): sub-modules prove
# `chk n t_k A_k F_k = true` by decide +kernel (each <= LEAF deg-leaves and <= SIZE nodes); the top module combines them
# with split_comb / forb_comb / chk_sound and cyc_inv into  ch_n_L : (hyps on g) -> (g contains cycle 0..L-1) -> False.
import json, sys, os
n=int(sys.argv[1]); L=sys.argv[2]; LEAF=int(os.environ.get('LEAF',90)); SIZE=int(os.environ.get('SIZE',600))
OUT=sys.argv[3]  # directory lean/src/K4D10S/CH
# VERDICT7 E2: certificates live in exterior/certs/ in the PR (exterior/ in the working dossier); CERTDIR overrides.
_here=os.path.dirname(os.path.abspath(__file__))
_cd=os.environ.get('CERTDIR') or next((d for d in (os.path.join(_here,'certs'),_here) if os.path.exists(os.path.join(d,f'cert_chord_{n}.json'))),None)
assert _cd, f'cert_chord_{n}.json not found in {_here}/certs or {_here}'
t=json.load(open(os.path.join(_cd,f'cert_chord_{n}.json')))['trees'][L]
def wr(p,x):  # rewrite only on change (keeps mtimes, so RESUME=1 rebuilds skip unchanged modules)
    if not (os.path.exists(p) and open(p).read()==x): open(p,'w').write(x)
def add(A,a,b): return A|(1<<(16*a+b))|(1<<(16*b+a))
def tobin(nd):
    if 'deg' in nd: core=('deg',nd['deg'])
    else:
        v=nd['br']; core=('deg',v)
        for w,ch in reversed(nd['ch']): core=('split',v,w,tobin(ch),core)
    for v,w,c in reversed(nd['f']): core=('forb',c,core)
    return core
B=tobin(t)
def stats(x):
    if x[0]=='deg': return (1,1)
    if x[0]=='forb': l,s=stats(x[2]); return (l,s+1)
    l1,s1=stats(x[3]); l2,s2=stats(x[4]); return (l1+l2,s1+s2+1)
memo={}
def st(x):
    k=id(x)
    if k not in memo: memo[k]=stats(x)
    return memo[k]
def lean(x):
    if x[0]=='deg': return f'.deg {x[1]}'
    if x[0]=='forb': return f'.forb [{",".join(map(str,x[1]))}] ({lean(x[2])})'
    return f'.split {x[1]} {x[2]} ({lean(x[3])}) ({lean(x[4])})'
A0=0
for i in range(int(L)): A0=add(A0,i,(i+1)%int(L))
subs=[]
H='hn g hsym hloop hdeg hfree'
def skel(x,A,F,depth):
    l,s=st(x)
    if l<=LEAF and s<=SIZE:
        k=len(subs); subs.append((x,A,F)); return f'(chk_sound {n} hn g hsym hloop hdeg hfree s{k}_t {A} {F} · s{k}_ok)'
    if x[0]=='forb':
        c=x[1]; return (f'(forb_comb {n} {H} (A := {A}) (F := {F}) [{",".join(map(str,c))}] (by decide) '
                        f'{skel(x[2],A,add(F,c[0],c[1]),depth+1)})')
    v,w=x[1],x[2]
    return (f'(split_comb g hsym (A := {A}) (F := {F}) (v := {v}) (w := {w}) (by decide) (by decide) '
            f'{skel(x[3],add(A,v,w),F,depth+1)} {skel(x[4],A,add(F,v,w),depth+1)})')
top=skel(B,A0,0,0)
os.makedirs(OUT,exist_ok=True)
base=f'N{n}L{L}'
for k,(x,A,F) in enumerate(subs):
    wr(f'{OUT}/{base}S{k}.lean',f'''module

public import K4D10S.ChordSound

@[expose] public section
set_option maxRecDepth 200000
namespace K4D10S.CS.{base}
def s{k}_t : T := {lean(x)}
theorem s{k}_ok : chk {n} s{k}_t {A} {F} = true := by decide +kernel
end K4D10S.CS.{base}
end
''')
imports='\n'.join(f'public import K4D10S.CH.{base}S{k}' for k in range(len(subs)))
wr(f'{OUT}/{base}.lean',f'''module

{imports}

public section
set_option maxRecDepth 200000
namespace K4D10S.CS.{base}
open K4D10S.CS
/-- Lemma CH({n}) for L = {L}: no C8-free graph on 0…{n-1} with min degree ≥ 4 contains the cycle 0,1,…,{int(L)-1}. -/
theorem ch (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hloop : ∀ a, g a a = false)
    (hdeg : ∀ v, v < {n} → 4 ≤ ((List.range {n}).filter (g v)).length) (hfree : C8free {n} g)
    (hc : ∀ i, i < {L} → g i ((i + 1) % {L}) = true) : False := by
  have hn : {n} ≤ 16 := by decide
  have hI : Inv g (cyc {L}) 0 := cyc_inv g hsym {L} (by decide) hc
  have hI' : Inv g {A0} 0 := hI
  exact {top} hI'
end K4D10S.CS.{base}
end
''')
print(base,'subs',len(subs),'tree leaves/size',st(B))
