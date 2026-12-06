import json,sys,typecp2
sys.argv=['x','0','0']
exec(open('qfilter43b.py').read().split("BV={e:")[0])
QD={n:(q,cq) for n,q,cq in Qs}
for name,F,mm in [('C7_14_235',[(1,3),(2,3)],[3,3,3,3]),('C6_15_8',[(1,3),(2,3)],[3,3,3,3])]:
    q,cq=QD[name]; CQ=[(a+4,b+4) for a,b in cq]
    r=typecp2.run(4,F,q=q,CQ=CQ,nmin=mm,target=0,timeout=300,workers=4,maxconn=2)
    print(name,mm,r['status'])
    if 'coreG' in r:
        print([e for e in r['coreG'] if e[0]<4 and e[1]>=4]); print([e for e in r['coreC'] if e[0]<4 and e[1]>=4]); print(r['types'])
