from itertools import combinations
from collections import Counter

def children(w, state):
    last, outs, adj = state
    v=len(adj)
    unused = [i for i,x in enumerate(last) if x < 0]
    for i,j in combinations(range(w),2):
        if [k for k in (i,j) if last[k]<0] != unused[:sum(last[k]<0 for k in (i,j))]:
            continue
        a,b=last[i],last[j]
        if a==b and a>=0: continue  # Parallel edges.
        for ss in combinations(range(4),2): # two slot half-edges, incoming first
            ti,tj,ui,uj = [k in ss for k in range(4)]
            if (a>=0 and ti==outs[i]) or (b>=0 and tj==outs[j]): continue
            if a>=0 and b>=0 and has_power(a,b,outs[i],outs[j],ti,tj,adj): continue
            next_last=list(last); next_last[i]=next_last[j]=v
            next_outs=list(outs); next_outs[i]=ui; next_outs[j]=uj
            next_adj=[list(x) for x in adj]+[[]]
            for u,t,o in [(a,ti,outs[i]),(b,tj,outs[j])]:
                if u<0: continue
                next_adj[u].append((v,o,t)); next_adj[v].append((u,t,o))
            yield next_last,next_outs,next_adj

def has_power(a,b,slot_a,slot_b,slot_va,slot_vb,adj):
    def walk(u,seen,k,q,arr):
        if u==b:
            q+=bool(arr or slot_b)+bool(slot_va or slot_vb)
            lo,hi=k+q,k+2*q
            return 1<<max(2,(lo-1).bit_length()) <= hi
        for z,local,dist in adj[u]:
            if z not in seen and walk(z,seen|{z},k+1,q+bool(arr or local),dist):
                return True
        return False
    return walk(a,{a},2,0,slot_a)

def count(w,cap,max_len):
    nodes=0; sizes=Counter()
    def search(state):
        nonlocal nodes
        nodes+=1
        if nodes>cap: raise TimeoutError
        k=len(state[2]); sizes[k]+=1
        if k>=max_len: return
        for nxt in children(w,state): search(nxt)
    try:
        search(([-1]*w,[None]*w,[]))
        exhaustive = max(sizes)<max_len
    except TimeoutError:
        exhaustive = False
    return exhaustive,sorted(sizes.items())
if __name__=='__main__':
    for w in range(2,6):
        print(w,count(w,500000,20),flush=True)
