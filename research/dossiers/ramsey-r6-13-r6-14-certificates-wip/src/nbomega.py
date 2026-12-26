# [HP] for circulant(n,D): omega of red/blue graphs via clique-through-0 (vertex-transitive): omega = 1 + omega(G[N(0)])
import sys,subprocess
from circ import circ,write,comp
def omegas(n,D,tag='/tmp/hp_nb'):
    M=circ(n,D); write(M,tag+'_r.txt'); write(comp(M),tag+'_b.txt')
    out=[]
    for f,nb in ((tag+'_r.txt',[j for j in range(n) if M[0][j]]),(tag+'_b.txt',[j for j in range(1,n) if not M[0][j]])):
        open(tag+'_s.txt','w').write(' '.join(map(str,nb)))
        o=subprocess.run(['./maxclq',f,'0',tag+'_s.txt'],capture_output=True,text=True).stdout.split()
        out.append(1+int(o[1]))
    return out
if __name__=='__main__':
    D0=[2,4,9,16,18,19,21,23,25,26,30,32,33,34,35,38,40,42,47,48,49,51,52,53,58,59,60,62,65,66,67,68,70,74,75,77,79,81,82,84,87,91,94,96,98,101,102,104,109,115,116,119,125,126,130,133,147,153]
    print('333',omegas(333,D0),flush=True)
    for n in range(int(sys.argv[1]),int(sys.argv[2])):
        D=sorted({max(1,min(n//2,round(d*n/333))) for d in D0})
        print(n,omegas(n,D),flush=True)
