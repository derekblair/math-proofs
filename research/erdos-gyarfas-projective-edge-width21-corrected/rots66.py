from collections import deque,Counter
from itertools import product

# The list FACES consists of the six oriented cells of HK Figure 3 item (29).
# Item (30) adds the oriented cell (6,10,11). Labels 0..5 lie on F.
# The chosen reduced witness uses only rim edges and CHOICES.
BASE = tuple(range(66))
RIM = tuple(zip(BASE,BASE[1:]+BASE[:1]))
FACES = [(0,1,7,10,6),(1,2,7),(2,3,8,14,13,12,11,10,7),(3,4,8),(4,5,9,14,8),(9,13,14)]
CHOICES = [(0,6),(1,7),(2,7),(3,8),(4,8),(5,9),(6,10),(7,10),(8,14),(9,14)]

def instance(sectors):
    faces=[BASE[::-1]]
    selected=list(RIM)
    for block,flip,both in sectors:
        v=lambda x: 6*block+(5-x if flip else x) if x<6 else 66+9*block+x-6
        faces += [tuple(v(x) for x in (f[::-1] if flip else f)) for f in FACES+([(6,10,11)] if both else [])]
        selected += [(v(a),v(b)) for a,b in CHOICES]
    rotations={}
    wedges={}
    for f in faces:
        for i,b in enumerate(f):
            a,c=f[i-1],f[(i+1)%len(f)]
            assert a not in wedges.setdefault(b,{}) or wedges[b][a]==c
            wedges[b][a]=c
    for v,w in wedges.items():
        neighbors=set(w)|set(w.values())
        assert len(neighbors) in [2,3]
        if len(neighbors)==2:
            a,b=next(iter(w.items()))
            rotations[v]=(a,b,(-1,v))
        else:
            a,b=next(iter(w.items()))
            c,=neighbors-{a,b}
            order=(a,b,c)
            assert all(order[(order.index(x)+1)%3]==y for x,y in w.items())
            rotations[v]=order
    d={}
    for x in rotations:
        d[x]={x:0}
        q=deque([x])
        while q:
            y=q.popleft()
            for z in rotations[y]:
                if isinstance(z,int) and z not in d[x]:
                    d[x][z]=d[x][y]+1
                    q.append(z)
    return rotations,d,selected

def forced(x,y,a,b,R,D,e):
    # tau sends x->a, y->b; rotations reverse.
    image={}
    pending=[(x,a),(y,b)]
    seen=set()
    while pending:
        x,a=pending.pop()
        # The missing ambient neighbor may be another listed vertex or
        # may coincide with the target of another unknown slot. Ignore it;
        # the checker never assumes different sentinels are distinct vertices.
        if not (isinstance(x,int) and isinstance(a,int)):
            continue
        if (x,a) in seen:
            continue
        seen.add((x,a))
        if x==a or (isinstance(x,int) and isinstance(a,int) and x<66 and a<66) or image.get(x,a)!=a or image.get(a,x)!=x:
            return False
        if isinstance(x,int) and isinstance(a,int) and D[x][a]<e:
            return False
        image[x]=a
        image[a]=x
        for i,y in enumerate(R[x]):
            if y in image:
                b=image[y]
                if b not in R[a]:
                    # A known b may be attached at the unknown slot.
                    if (-1,a) not in R[a]:
                        return False
                    j=R[a].index((-1,a))
                else:
                    j=R[a].index(b)
                pending.extend((R[x][(i+h)%3],R[a][(j-h)%3]) for h in [1,2])
    return True

def run(e,t):
    Ct=Counter()
    for j in range(11):
        for flip0,flipj,a,b in product([False,True],repeat=4):
            if (j!=0 and not (a or b)) or (j==0 and (flip0!=flipj or a!=b)):
                continue
            S=[(0,flip0,a)]+([(j,flipj,b)] if j else [])
            R,D,E=instance(S)
            for i,(x,y) in enumerate(E):
                # At least one edge from block zero unless both on face.
                if i<66 or i>=76:continue
                for z,w in E[:66] + (E[76:] if j else E[66:76]):
                    for a0,b0 in [(z,w),(w,z)]:
                        if min(D[x][a0],D[y][b0])<e:
                            continue
                        Ct['distance']+=1
                        if not t or forced(x,y,a0,b0,R,D,e):
                            Ct['possible']+=1
                            Ct['rim']+=int(z<66 and w<66)
                            if (x<66)!=(a0<66) or (y<66)!=(b0<66):
                                Ct['face_off']+=1
                            else:
                                assert not a and (x,y)==(66,70)
                                Ct['omitted']+=1
    return Ct

if __name__=='__main__':
    marks=run(17,True)
    assert dict(marks)=={"distance":95328,"possible":1354,"face_off":1354,"rim":1330}
    print('66-seat e17 rotation cases',tuple(sorted(marks.items())))
