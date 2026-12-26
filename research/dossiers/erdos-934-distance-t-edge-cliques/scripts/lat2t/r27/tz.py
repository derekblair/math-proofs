import pickle,sys,time
sys.path.insert(0,'../r21')
from g6_enum import key
import gen27
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
sel=[p for p in P if p['cp2']==p['cp3']==p['e']==0 and p['n222']==10 and p['types']==(((2,4,4,0),1),((4,4,4,0),21))]
sel+= [p for p in P if p['cp2']==0 and p['n222']==6 and p['n333']==222 and p['E'].get((3,3))==327 and p['E'].get((2,4))==24]
for p in sel[:3]:
    for mode in ['lpz','ipz']:
        t=time.time(); st,c,n=gen27.test_z(p,lp=(mode=='lpz'),tl=300); print(mode,st,n,"%.1fs"%(time.time()-t),p['types'],p['n222'],flush=True)
