import json,sys,time,typecp2x
sys.argv=['x','0','0']
exec(open('qfilter43b.py').read().split("BV={e:")[0])
QD={n:(q,cq) for n,q,cq in Qs}
r=json.load(open('ext43.json'))
pick=[x for x in r if x[3] and x[0].startswith(sys.argv_job if False else 'C7_13') and x[1]==[[1,2],[1,3],[2,3]]][0]
name,F,_,bad=pick; q,cq=QD[name]; m=bad[0]
print(name,F,m,cq,flush=True)
CQ=[(a+4,b+4) for a,b in cq]
for lab,kw in [('full',{}),('-corecore',{'skip':('corecore',)}),('-coreext',{'skip':('coreext',)}),('-sharp',{'skip':('sharp',)}),('-k8',{'skipk':(8,)}),('-k7',{'skipk':(7,)})]:
    t=time.time(); res=typecp2x.run(4,[tuple(e) for e in F],q=q,CQ=CQ,nmin=m,timeout=300,workers=4,maxconn=1,**kw)
    print(lab,res['status'],round(time.time()-t,1),flush=True)
