import sys; sys.path.insert(0,'/var/tmp/ver934-6')
from v_tgl2_budget import *
lo,hi=int(sys.argv[1]),int(sys.argv[2]); worst=(0,0); worst3=(0,0)
for t in range(lo,hi+1):
    e=mpf(10)**(-(mpf('1.25')*t+7)); n=mpf(4)**t/54
    b=best(t,e,kmax=400); b3=best(t,e,kmax=400,K3=mpf(132))
    nb=b[0]*n if b else mpf(9); nb3=b3[0]*n if b3 else mpf(9)
    worst=max(worst,(nb,t)); worst3=max(worst3,(nb3,t))
    print(t,mp.nstr(nb,5),mp.nstr(nb3,5),flush=True)
print("WORST",mp.nstr(worst[0],6),worst[1],"WORST K3=132",mp.nstr(worst3[0],6),worst3[1],flush=True)
