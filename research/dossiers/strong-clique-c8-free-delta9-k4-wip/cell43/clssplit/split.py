# split K4D9P.L43.Cls<k> into Cls<k>a.. (same namespace/names, verbatim blocks); Cls<k> becomes a re-export (packaging only)
import re, sys, os, shutil
D='/workspace/research/STRC6/k4d9/lean_probe/src/K4D9P/L43'; LIM=int(sys.argv[1]); ks=sys.argv[2:]
for k in ks:
    f='%s/Cls%s.lean'%(D,k); t=open(f).read()
    shutil.copy(f, 'Cls%s.lean.orig'%k)
    i=t.index('/-- F = '); head=t[:i]; j=t.rindex('end K4D9P.L43.Cls'); tail=t[j:]; body=t[i:j]
    blocks=['/-- F = '+b for b in body.split('/-- F = ')[1:]]
    assert ''.join(blocks)==body
    parts=[]; cur=[]; s=0
    for b in blocks:
        bx=int(re.search(r'box (\d+)',b).group(1))
        if cur and s+bx>LIM: parts.append(cur); cur=[]; s=0
        cur.append(b); s+=bx
    parts.append(cur)
    names=[]
    for n,p in enumerate(parts):
        nm='Cls%s%s'%(k,chr(97+n)); names.append(nm)
        h=head.replace('block %s:'%k,'block %s, part %s (split of Cls%s for the 1000 MiB cap; packaging only):'%(k,chr(97+n),k))
        assert h!=head
        open('%s/%s.lean'%(D,nm),'w').write(h+''.join(p)+tail)
        print(nm, sum(int(re.search(r'box (\d+)',b).group(1)) for b in p), len(p))
    hdr='module\n\n'+''.join('public import K4D9P.L43.%s\n'%nm for nm in names)+'\n/-! (4,3) class certificates at Δ = 9, block %s: re-export of %s (split for the 1000 MiB cap; packaging only, statements and names unchanged; native, Neon review pending). -/\n'%(k,', '.join(names))
    open(f,'w').write(hdr)
    print(k, names)
