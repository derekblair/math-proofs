def pack(d,weights):
 T=[0]*(d+1)
 for n in range(1,d+1):T[n]=max([0]+[T[n-len]+q for len,q in weights.items() if len<=n])
 return T[d]
# Half-units; every run's slot cost is its length plus 1 gap.
assert pack(13,{2:2,3:2,4:4,5:6})==14
assert pack(14,{2:2,3:3,4:4,5:6,6:7,7:8})==16
assert all(5*v<=6*k for k,v in {2:2,3:3,4:4,5:6,6:7,7:8}.items())
print('maximum paired-block donor outflow: d13 ordinary 7, d14 general 8; d>=15 uses 3d/5')
