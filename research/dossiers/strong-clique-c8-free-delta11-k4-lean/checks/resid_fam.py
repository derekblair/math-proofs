import pickle, itertools, collections
R=pickle.load(open('w70_stair_resid.pkl','rb'))
def ham_path(Gadj,u,v,verts):
    others=[x for x in verts if x not in (u,v)]
    for perm in itertools.permutations(others):
        seq=(u,)+perm+(v,)
        if all(seq[i+1] in Gadj[seq[i]] for i in range(len(seq)-1)): return seq
    return None
stats=collections.Counter(); left=[]
for F,n in R:
    Fs=set(F); V=range(7)
    Gadj={x:set(y for y in V if y!=x and (min(x,y),max(x,y)) not in Fs) for x in V}
    P=[x for x in V if n[x]>=6]; X=[x for x in V if n[x]<=5]
    FP=[(a,b) for a,b in F if a in P and b in P]
    done=None
    for u,v in FP:
        if ham_path(Gadj,u,v,V): done='C1'; break
    if not done:
        X5=[x for x in X if n[x]==5]
        for u,v in FP:
            for a,b in ((u,v),(v,u)):
                for x1,x2,x3 in itertools.permutations(X5,3):
                    if (min(a,x1),max(a,x1)) in Fs and (min(b,x3),max(b,x3)) in Fs and x2 in Gadj[x1] and x3 in Gadj[x2]:
                        done='C3'; break
                if done: break
            if done: break
    stats[done]+=1
    if not done: left.append((F,n))
print(stats)
print(len(set(tuple(F) for F,n in left)),'F classes left')
for F,n in left[:8]: print(F,n)
pickle.dump(left,open('resid_left.pkl','wb'))
