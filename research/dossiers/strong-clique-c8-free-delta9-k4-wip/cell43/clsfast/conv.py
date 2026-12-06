# Cls part: proofs `by decide +kernel` of `classOK F need R = true` -> `classOK_of_classOKF _ _ _ (by decide +kernel)` (statements unchanged)
import sys, re, shutil
D='/workspace/research/STRC6/k4d9/lean_probe/src/K4D9P/L43'
for nm in sys.argv[1:]:
    f='%s/%s.lean'%(D,nm); t=open(f).read(); shutil.copy(f, nm+'.lean.pre')
    assert 'public import K4D9P.Box\n' in t
    t=t.replace('public import K4D9P.Box\n','public import K4D9P.BoxF\n')
    n0=len(re.findall(r'^theorem cls_\S+ : classOK .* = true := by decide \+kernel$',t,re.M))
    t2=re.sub(r'^(theorem cls_\S+ : classOK .* = true := )by decide \+kernel$', r'\1classOK_of_classOKF _ _ _ (by decide +kernel)', t, flags=re.M)
    assert n0==t.count('\ntheorem ') and n0>0, (nm,n0)
    open(f,'w').write(t2.replace('(packaging only)','(packaging only; proofs via K4D9P.classOK_of_classOKF)').replace('packaging only):','packaging only; proofs via K4D9P.classOK_of_classOKF):')); print(nm,n0)
