# [HP] Build Neon's "Bridge" orbit hypergraphs (my reconstruction of their description)
import sys, itertools
import km_dump as K
a5=K.A5_6
def gen(gs,n): return K.gen_group(gs,n)
stab0=[p for p in a5 if p[0]==0]            # D10
stab3=[p for p in a5 if set(p[:3])=={0,1,2}] # S3 (3+3 split)
print('D10',len(stab0),'S3',len(stab3))
def lift6(p): return [0,1,2,3]+[4+x for x in p]
s3_4=[[1,0,2,3]+list(range(4,10)),[1,2,0,3]+list(range(4,10))]
which=sys.argv[1]
if which=='b2':
    basis=K.rref_masks([0b0000001111,0b1111110000,(1<<3)|(1<<4)]); gens=s3_4+[lift6(p) for p in stab0]; name='Bridge[10,3,2]+S3xD10'
elif which=='b4':
    basis=K.rref_masks([0b0000001111,0b1111110000,(1<<3)|(1<<4)|(1<<5)|(1<<6)]); gens=s3_4+[lift6(p) for p in stab3]; name='Bridge[10,3,4]+S3xS3'
elif which=='se':
    basis=K.rref_masks([0b0000001111,0b1111110000]); gens=s3_4+[lift6(p) for p in stab0]; name='SplitEdel+S3xD10'
K.DUMP=sys.argv[2]
K.solve_km_fast(name,10,basis,gens)
