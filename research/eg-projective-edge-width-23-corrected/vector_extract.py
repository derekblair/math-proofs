"""Optional independent Figure 2/3 graph extraction (uses preinstalled PyMuPDF)."""
import fitz,math,json,sys
from collections import defaultdict

def graph(page):
    drawings=page.get_drawings()
    dots=[]
    for p in drawings:
        R=p['rect']
        if p['type']=='f' and len(p['items'])==4 and all(x[0]=='c' for x in p['items']) and 2.7<R.width<3.4 and abs(R.width-R.height)<0.02:
            x,y=(R.x0+R.x1)/2,(R.y0+R.y1)/2
            if not any(math.hypot(x-u,y-v)<0.2 for u,v in dots):
                dots.append((x,y))
    def segments(items):
        for x in items:
            if x[0]=='l':
                yield x[1],x[2]
            elif x[0]=='qu':
                q=x[1]
                v=(q.ul,q.ur,q.lr,q.ll)
                yield from zip(v,v[1:]+v[:1])
    g=defaultdict(set)
    for p in drawings:
        if p['type'] not in {'s','fs'}:
            continue
        for A,B in segments(p['items']):
            u,v=B.x-A.x,B.y-A.y
            length=math.hypot(u,v)
            if length<0.4:continue
            prog=[]
            for i,(x,y) in enumerate(dots):
                r,s=x-A.x,y-A.y
                d=(u*s-v*r)/length
                k=(u*r+v*s)/length
                if abs(d)<0.72 and -0.72<k<length+0.72:
                    prog.append((k,i))
            for (_,a),(_,b) in zip(sorted(prog),sorted(prog)[1:]):
                g[a].add(b);g[b].add(a)
    assert len(g)==len(dots),(len(g),len(dots),[dots[x] for x in range(len(dots)) if x not in g])
    paths=[]
    todo=set(g)
    while todo:
        C={todo.pop()}
        stack=list(C)
        while stack:
            u=stack.pop()
            for v in g[u]&todo:
                C.add(v);todo.remove(v);stack.append(v)
        assert all(2<=len(g[u])<=3 for u in C),[(u,dots[u],[dots[v] for v in g[u]]) for u in C if not 2<=len(g[u])<=3]
        bottom=tuple(sorted((u for u in C if max(dots[x][1] for x in C)-dots[u][1]<0.72),key=lambda u:dots[u][0]))
        assert all(b in g[a] for a,b in zip(bottom,bottom[1:])),[dots[x] for x in C]
        rot={u:sorted(g[u],key=lambda v:math.atan2(dots[v][1]-dots[u][1],dots[v][0]-dots[u][0])) for u in C}
        darts={(u,v) for u in C for v in g[u]}
        bounded=[]
        while darts:
            a,b=min(darts)
            Q=[]
            while (a,b) in darts:
                darts.remove((a,b));Q.append(a)
                a,b=b,rot[b][(rot[b].index(a)+1)%len(rot[b])]
            assert a==Q[0]
            bounded.append(Q)
        area=lambda Q:sum(dots[a][0]*dots[b][1]-dots[a][1]*dots[b][0] for a,b in zip(Q,Q[1:]+Q[:1]))
        outside=max(bounded,key=lambda f:abs(area(f)))
        bounded.remove(outside)
        rim=tuple(zip(bottom,bottom[1:]))
        choices=[]
        for a,b in rim:
            Fs=[f for f in bounded if a in f and b in f and 1 in {(f.index(a)-f.index(b))%len(f),(f.index(b)-f.index(a))%len(f)}]
            assert len(Fs)==1,(a,b,Fs)
            f=Fs[0]
            if f[(f.index(a)+1)%len(f)]!=b:
                f=f[::-1]
            t=f.index(a)
            choices.append(f[t:]+f[:t])
        off=sorted(C-set(bottom),key=lambda i:dots[i])
        labels={v:i for i,v in enumerate(bottom+tuple(off))}
        prob=(round(max(dots[u][1] for u in C),2),min(dots[u][0] for u in C))
        # Harmonize all oriented bounded walks with the named bottom direction.
        a,b=rim[0]
        first=next(f for f in bounded if a in f and b in f
                   and 1 in {(f.index(a)-f.index(b))%len(f),(f.index(b)-f.index(a))%len(f)})
        if first[(first.index(a)+1)%len(first)]!=b:
            bounded=[f[::-1] for f in bounded]
        def canon(f):
            t=f.index(min(f))
            return f[t:]+f[:t]
        cells=sorted(canon(list(map(labels.get,f))) for f in bounded)
        paths.append((prob,{'chain':[list(map(labels.get,f)) for f in choices],
                             'cells':cells},sorted(map(len,bounded))))
    paths.sort(key=lambda p:(round(p[0][0]/5),p[0][1]))
    return paths

if __name__=='__main__':
    assert len(sys.argv)==2
    doc=fitz.open(sys.argv[1])
    out=[]
    for p in (9,10):
        graphs=graph(doc[p])
        for pos,entry,sizes in graphs:
            print(p+1,pos,tuple(map(len,entry["chain"])),sizes,file=sys.stderr)
            out.append(entry)
    print(json.dumps(out,separators=(',',':')))
