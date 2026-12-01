blocked_b = {2,4,6,12,14,28,30}
blocked_q = {3,5,7,11,15,21,27,31}
def least(offset, length, blocked):
    return next(t for t in range(1,33)
                if t+offset not in blocked and t+length-offset not in blocked)
assert (mins := {
    L: min(e + least(a,L,blocked_b) + least(d,L,blocked_q)
           for a in range(1,L-1) for d in range(1,L-a)
           if (e:=L-a-d)>0) for L in (3,5,7)
}) == {3:14,5:11,7:7}
print('FOUR-PORT-GEODESICS', mins)
