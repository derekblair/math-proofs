from collections import defaultdict
from itertools import combinations

INITIAL=(0,0,0,())
def step(s,letter):
    side,x,y,e=s
    if letter==0:return 1-side,x,y,e
    d=1 if side==0 else -1
    u=x+d*(letter==1);v=y+d*(letter==2)
    f=(*((x,y) if side==0 else (u,v)),letter)
    counts=dict(e)
    counts[f]=counts.get(f,0)+d
    if counts[f]==0: del counts[f]
    return 1-side,u,v,tuple(sorted(counts.items()))

def meet(length):
    h=length//2; ends=defaultdict(list); state_path=[INITIAL]; seen={INITIAL}; path=[]
    def visit():
        s=state_path[-1]
        for i in range(3):
            t=step(s,i)
            if t in seen:continue
            if len(path)+1==h:
                for P,S in ends[t]:
                    if not any(z in seen for z in S):
                        return tuple(path)+(i,)+P[::-1]
                ends[t].append((tuple(path)+(i,),tuple(state_path[1:])))
            else:
                path.append(i);state_path.append(t);seen.add(t)
                got=visit()
                if got:return got
                seen.remove(t);state_path.pop();path.pop()
    return visit(),sum(map(len,ends.values()))

if __name__=="__main__":
    for n in (4,8,16,32):
        path,count=meet(n)
        if path:
            states=[INITIAL]
            for i in path:states.append(step(states[-1],i))
            assert len(path)==n and states[-1]==INITIAL and len(set(states[:-1]))==n
        print(n,count,path,flush=True)
