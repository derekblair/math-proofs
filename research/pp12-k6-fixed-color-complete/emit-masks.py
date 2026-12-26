from profiles import *
import io
with contextlib.redirect_stdout(io.StringIO()):
    R=list(types())
print(cuts)
for _,S,_ in R:
    print([mask(M[i][1])for i in sorted(set(S))if S.count(i)==2])
