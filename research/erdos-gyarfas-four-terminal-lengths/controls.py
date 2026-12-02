from cover3 import catalog, search
from itertools import combinations

# Path 0-1-2-3 plus the 0-4-3 ear: required designated incidences
# at {0,3} are met, C5 is the only cycle, possible terminal paths
# are exactly {2,3}. Interior path incidences are intentionally
# exempt in this positive control, never in the theorem runs.
S=(2,3)
X=[it for it in catalog(S) if it.V==(0,3) and it.W==(1,1)]
assert len(X)==1 and X[0].K==((0,3),)
r,n=search(S,controls=True,required=(0,3))
assert r and n>0
print('Positive partial weighted cover on a literal C5 verified')
# Path 0..6 and one virtual hub with arms 2,1,2 to 0,3,6.
# The route spectra are {4,6}; hub cycles have lengths 6,6,10.
S=(4,6)
X=[it for it in catalog(S) if it.V==(0,3,6) and it.W==(2,1,2)]
assert len(X)==1 and X[0].K==((0,6),)
r,n=search(S,controls=True,required=(0,3,6))
assert r and n>0
print('Positive three-contact weighted-cover control verified')
