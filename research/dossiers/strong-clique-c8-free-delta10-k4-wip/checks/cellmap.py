# Cell map at Delta=D: naive bound B(|U|,T) = D|U| + max_partition sum h(t_i), h(t)=ex(2t+1,C8) (Afzaly-McKay, true values)
# and h_lean (values available as Lean lemmas from K4D11: h(1)=3,h(2)=10,h(3)=21,h(4)=24 (Lemma B), h(5)<=34 (Ex11_34), h(6),h(7) CPW 42,56).
import sys
D=int(sys.argv[1]) if len(sys.argv)>1 else 10
ex={1:0,2:1,3:3,4:6,5:10,6:15,7:21,8:22,9:24,10:27,11:31,12:36,13:42,14:43,15:45}
htrue={0:0,1:3,2:10,3:21,4:24,5:31,6:42,7:45}
hlean={0:0,1:3,2:10,3:21,4:24,5:34,6:42,7:56}
def parts(n,m=None):
    m=m or n
    if n==0: yield []; return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield [k]+p
def best(T,h):
    return max((sum(h[t] for t in p),p) for p in parts(T)) if T>0 else (0,[])
tgt=7*(D-3)
for u in range(0,8):
    for T in range(0,8-u):
        bt,pt=best(T,htrue); bl,pl=best(T,hlean)
        Bt=D*u+bt; Bl=D*u+bl
        flag='BREAK' if Bt>tgt else ('lean-only' if Bl>tgt else 'ok')
        print(f"({u},{T}) true {Bt:3d} {pt}  lean {Bl:3d} {pl}  {flag}")
