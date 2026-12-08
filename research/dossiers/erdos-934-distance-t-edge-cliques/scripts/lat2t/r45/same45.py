# Round 45: corroborate _57 steps 2-3 in the WORLD local model: force the (3,3,4,1) at y1 to double branch 0 (u0) or
# branch 1 (its own private branch, SAME); both should be INFEASIBLE, and branch 2 (cross) FEASIBLE.
import local45 as L
for b in (0,1,2):
    def extra(m,a,X,N3,y1,y2,p1,b=b):
        xd=[x for x in X if x[0]==y1 and x[1]=='d'][0]
        m.Add(sum(a[xd,y] for y in p1 if (xd,y) in a and N3[y][0][0]==b)>=(2 if b not in (0,1) else 1))
    res,sol,nc=L.solve(1,1,True,extra=extra,tl=300)
    print('WORLD, (3,3,4,1) at y1 doubles branch',b,'->',res,flush=True)
