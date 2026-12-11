# Compares my profile sets with neon28's verify_r10.py enumeration, as sets of canonical keys.
import sys, pickle
from g6_enum import profiles, key
v={}; src=open('/var/tmp/e934/r19/verify_r10.py').read().split("if __name__")[0]; exec(compile(src,'v','exec'),v)
def akey(p):
    nf=tuple(sorted(((t[0],t[1],t[2],t[3]),c) for t,c in p['nonfree']))
    return (p['cp2'],p['cp3'],p['e'],p['lam2'],p['n111'],p['n222'],p['n333'],nf,tuple(p['edges']))
for kp in map(int,sys.argv[1:]):
    M=profiles(kp); A=v['enumerate_profiles'](kp)
    km=set(map(key,M)); ka=set(map(akey,A))
    print("k",kp,"mine",len(km),"agy",len(ka),"mine-agy",len(km-ka),"agy-mine",len(ka-km)); sys.stdout.flush()
    pickle.dump(M,open(f'/var/tmp/e934/r21_prof{kp}.pkl','wb'))
