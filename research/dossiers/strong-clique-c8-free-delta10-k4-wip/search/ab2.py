import json,sys,typecp2x
sys.argv=['x','0','0']
exec(open('qfilter43b.py').read().split("BV={e:")[0])
QD={n:(q,cq) for n,q,cq in Qs}
q,cq=QD['C7_13_135']; CQ=[(a+4,b+4) for a,b in cq]
r=typecp2x.run(4,[(1,2),(1,3),(2,3)],q=q,CQ=CQ,nmin=[7,9,9,9],timeout=300,workers=4,maxconn=1,skipk=(8,))
print(r['status'])
print('UQ G',[e for e in r['coreG'] if e[0]<4 and e[1]>=4])
print('UQ C',[e for e in r['coreC'] if e[0]<4 and e[1]>=4])
print('QQ extra G',[e for e in r['coreG'] if e[0]>=4 and (e[0]-4,e[1]-4) not in set(map(tuple,cq))])
for t in r['types']: print(t)
