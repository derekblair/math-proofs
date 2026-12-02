import json,sys,time,typecp2x
sys.argv=['x','0','0']
exec(open('qfilter43b.py').read().split("BV={e:")[0])
QD={n:(q,cq) for n,q,cq in Qs}
q,cq=QD['C7_13_135']; CQ=[(a+4,b+4) for a,b in cq]
t=time.time()
r=typecp2x.run(4,[(1,2),(1,3),(2,3)],q=q,CQ=CQ,nmin=[7,9,9,9],timeout=300,workers=4,maxconn=0,skip=('corecore','sharp'))
print(r['status'],time.time()-t)
