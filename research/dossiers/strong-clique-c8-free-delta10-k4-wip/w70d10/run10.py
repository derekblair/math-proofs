import sys, pickle, w70lib10 as w
sys.setrecursionlimit(10000)
for p in range(2,8):
    tr=w.T(p); tree=tr.solve([None]*21)
    print('p',p,'leaves',w.leaves(tree),dict(tr.stats),flush=True)
    pickle.dump(tree,open(f'tree10_p{p}.pkl','wb'))
