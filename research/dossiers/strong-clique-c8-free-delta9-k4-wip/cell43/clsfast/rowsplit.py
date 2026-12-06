# split a single-certificate Cls module by box rows (K4D9P.classOK_of_rows); statement of cls_* unchanged
import sys, re, ast, shutil
D='/workspace/research/STRC6/k4d9/lean_probe/src/K4D9P/L43'; LIM=int(sys.argv[1])
def capU(F,x): return 9-(3-sum(1 for e in F if x in e))
for nm in sys.argv[2:]:
    f='%s/%s.lean'%(D,nm); t=open(f).read(); shutil.copy(f, nm+'.lean.prerow')
    th=re.findall(r'^theorem (cls_\S+) : classOK (\[.*?\]) (\d+) (R_\S+) = true := .*$',t,re.M); assert len(th)==1, nm
    cname,Fs,need,Rn=th[0]; need=int(need); F=ast.literal_eval(Fs.replace('(','[').replace(')',']')); c=[capU(F,x) for x in range(4)]
    def row(a): return sum(1 for b in range(c[1]+1) for d in range(c[2]+1) if a+b+d<=need and need-(a+b+d)<=c[3])
    rows=[(a,row(a)) for a in range(c[0]+1)]
    groups=[]; cur=[]; s=0
    for a,k in rows:
        if cur and s+k>LIM: groups.append(cur); cur=[]; s=0
        cur.append(a); s+=k
    groups.append(cur)
    i=t.index('/-- F = '); j=t.rindex('end K4D9P.L43.Cls'); head=t[:i]; tail=t[j:]; blk=t[i:j]
    k=blk.index('\ntheorem '); defpart=blk[:k+1]
    sfx=cname[4:]
    def rowthm(a): return 'theorem row_%s_%d : rowOK %s %d %s %d = true := by decide +kernel\n\n'%(sfx,a,Fs,need,Rn,a)
    mods=[]
    for g,As in enumerate(groups):
        mn='%sR%d'%(nm,g); mods.append(mn)
        h=head if g==0 else head.replace('public import K4D9P.BoxF\n','public import K4D9P.BoxF\npublic import K4D9P.L43.%sR0\n'%nm)
        h=re.sub(r'/-! (.*?) -/', lambda m_: '/-! %s — rows a ∈ %s of %s (K4D9P.classOK_of_rows). -/'%(m_.group(1)[:m_.group(1).index(':')], As, cname), h, count=1, flags=re.S)
        body=(defpart if g==0 else '')+''.join(rowthm(a) for a in As)
        open('%s/%s.lean'%(D,mn),'w').write(h+body+tail)
    fh=head.replace('public import K4D9P.BoxF\n',''.join('public import K4D9P.L43.%s\n'%m for m in mods))
    cases=''.join('    | %d, _ => row_%s_%d\n'%(a,sfx,a) for a,_ in rows)
    fin='theorem %s : classOK %s %d %s = true :=\n  classOK_of_rows %s %d %s %d (by decide) fun a ha =>\n    match a, ha with\n%s    | _ + %d, h => absurd h (by omega)\n\n'%(cname,Fs,need,Rn,Fs,need,Rn,c[0]+1,cases,c[0]+1)
    open(f,'w').write(fh+fin+tail)
    print(nm, cname, c, rows, groups, mods)
