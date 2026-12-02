import re,sys,os
roots=['/workspace/research/STRC6/k4d10/lean/src','/workspace/research/STRC6/kgen/src','/workspace/research/STRC6/k4d10/lean/kglow_src']
imp=re.compile(r'^\s*(public\s+)?import\s+(\S+)',re.M)
def path(m):
    for r in roots:
        p=r+'/'+m.replace('.','/')+'.lean'
        if os.path.exists(p): return p
cache={}
def deps(m, pub_only=False):
    p=path(m)
    if not p: return []
    return [(bool(a),b) for a,b in imp.findall(open(p).read())]
def closure(m, mode):  # mode 'all' or 'public' (transitively follow public imports beyond first level)
    seen=set(); st=[m]; ext=set()
    first=True
    while st:
        x=st.pop()
        for pub,d in deps(x):
            if mode=='public' and x!=m and not pub: continue
            if d in seen: continue
            seen.add(d)
            if path(d): st.append(d)
            else: ext.add(d.split('.')[0])
    loc=[s for s in seen if path(s)]
    return len(loc), sorted(ext)
for m in sys.argv[1:]:
    print(m, closure(m,'all'), closure(m,'public')[0])
