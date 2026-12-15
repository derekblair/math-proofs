import itertools, collections, pickle
exec(open('stair_route.py').read().split("f70=check")[0])
f70=check(7,lambda d:min(11,5+d),lambda f:36+f,'W70')
pickle.dump(f70,open('w70_stair_resid.pkl','wb'))
cls=collections.Counter(tuple(F) for F,n in f70)
print('F classes in residual',len(cls))
P=collections.Counter(sum(1 for v in n if v>=6) for F,n in f70); print('p distribution',sorted(P.items()))
