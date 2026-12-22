from itertools import combinations, product

def dsum(n, special=False):
    h=0
    out=0
    while (tail:=n-(h+1)*(h+2)//2-h*special)>0:
        out+=tail
        h+=1
    return out

def predicted(n):
    return n*n+n*(dsum(n)+dsum(n-1,True))

def mk_masks(tlo,thi):
    return [(a,b,((1<<(b-a+1))-1)<<(a-tlo))
            for a in range(tlo,thi+1) for b in range(a,thi+1)]

def literal_cost(job,reg):
    a,b,goal=job
    masks=[mask for x,y,mask in reg if a<=x<=y<=b]
    if not masks:return None
    for k in range(1,len(masks)+1):
        for keep in combinations(masks,k):
            cov=0
            for z in keep:cov|=z
            if cov==goal:return k
    return None

def exhaustive(left,right):
    n=len(left)
    ticks=range(left[0],right[-1]+1)
    ints=mk_masks(left[0],right[-1])
    jobs=[r for r in ints if r[0] in left and r[1] in right]
    opt={}
    count=0
    for reg in combinations(ints,2*n-1):
        count+=1
        p=max(sum(a<=t<=b for a,b,_ in reg) for t in ticks)
        total=0
        for job in jobs:
            r=literal_cost(job,reg)
            if r is None:break
            total+=r
        else:
            opt[p]=min(total,opt.get(p,total))
    assert opt[1]==n**3
    assert min(v for p,v in opt.items() if p<=2)==predicted(n)
    assert min(opt.values())==2*n*n-(2*n-1)
    return count

checked=0
for left,right in [((0,),(1,)),((0,1),(2,3)),((0,2),(3,6)),((0,1),(5,6)),
                   ((0,2),(4,6)),((0,1,2),(3,4,5)),((0,1,2),(4,5,6))]:
    checked+=exhaustive(left,right)

def canon(p,h):
    return [] if h==0 else [canon(q,h-1) for q in range(1,p+1)]
def level_count(tr,h):
    return 1 if h==0 else 1+sum(level_count(c,h-1) for c in tr)
def prune(t,h,N):
    assert h>=0
    nodes_at_cut=[]
    def visit(t,d):
        if d==h:return
        for c in t:
            if d==h-1:nodes_at_cut.append((t,c))
            visit(c,d+1)
    visit(t,0)
    # Remove via identity, as sibling leaves are structurally equal.
    rem=level_count(t,h)-N
    assert 0<=rem<=len(nodes_at_cut)
    for a,b in reversed(nodes_at_cut[-rem:] if rem else []):
        del a[next(i for i,c in enumerate(a) if c is b)]
    return t
def normal(n):
    if n==1:return []
    h=1
    while (h+1)*(h+2)//2<n:h+=1
    return prune(canon(2,h),h,n)
def special(n):
    h=0
    while (h+1)*(h+2)//2+h<n-1:h+=1
    tr=[canon(1,h-1),canon(2,h)] if h else [canon(2,0)]
    if h:
        # For h>0 the normal root branch has adjusted-depth cap h-1,
        # and the special branch has adjusted-depth cap h.
        rem=(h+1)*(h+2)//2+h-(n-1)
        for i,depth in [(0,h-1),(1,h)]:
            shall=level_count(tr[i],depth-1) if depth else 0
            can=level_count(tr[i],depth)-shall
            cut=min(rem,can)
            cur=level_count(tr[i],depth)-cut
            if cur==0: tr[i]=None
            else: tr[i]=prune(tr[i],depth,cur)
            rem-=cut
        assert rem==0
        assert tr[1] is not None
        if tr[0] is None:tr=tr[1:]
    return tr
def map_tree(tr,anchors,extension=None):
    reg=[]
    a=iter(reversed(anchors))
    def recurse(t,parent,stretch=False):
        i=next(a)
        if parent is not None:
            reg.append((i,extension if stretch else parent-1))
        for child in t:recurse(child,i,i==anchors[-1] and child is t[-1] and extension is not None)
    recurse(tr,None)
    assert next(a,None) is None
    return reg

def greedy(job,reg):
    a,b=job
    r=a
    ans=0
    relevant=[(x,y) for x,y in reg if a<=x<=y<=b]
    while r<=b:
        y=max(y for x,y in relevant if x<=r<=y)
        r=y+1
        ans+=1
    return ans

for n in range(2,81):
    left=[3*i+i%2 for i in range(n)]
    right=[left[-1]+2+4*j+j%3 for j in range(n)]
    leftreg=map_tree(special(n),left,right[0])
    rr=map_tree(normal(n),sorted(-t for t in right))
    reg=leftreg+[(left[-1],right[0])]+[(-y,-x) for x,y in rr]
    assert len(reg)==2*n-1
    assert max(sum(a<=t<=b for a,b in reg) for t in range(left[0],right[-1]+1))<=2
    assert sum(greedy(z,reg) for z in product(left,right))==predicted(n)
assert [predicted(n) for n in range(1,7)]==[1,6,18,40,70,114]
print(checked,"exhaustive registry cases with literal covers; certified schedules n=2..80")
