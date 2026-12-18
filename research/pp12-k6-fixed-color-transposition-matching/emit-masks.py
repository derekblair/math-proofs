from doubled import *
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    types=parts()
print([sum(1<<I[e]for e in E if i in e)for i in range(1,6)])
for x,s in types:
    print([sum(1<<I[e]for e in M)for n,M in zip(x,matchings)if n==2])
