# [HP] variants: code basis x permutation group for Kramer-Mesner sign/perm orbits in PG(9,3)
import sys
import km_dump as K
a5=K.A5_6
def lift6(p): return [0,1,2,3]+[4+x for x in p]
I10=list(range(10))
stab0=[p for p in a5 if p[0]==0]
c5=[p for p in stab0 if K.compose(p,K.compose(p,p))!=list(range(6)) and p!=list(range(6)) and len(K.gen_group([p],6))==5][:1]
codes={'se':[0b0000001111,0b1111110000],'b2':[0b0000001111,0b1111110000,24],'b4':[0b0000001111,0b1111110000,(1<<3)|(1<<4)|(1<<5)|(1<<6)],
 'edel':[0b1111110000]}
s3=[[1,0,2,3]+I10[4:],[1,2,0,3]+I10[4:]]; c3=[[1,2,0,3]+I10[4:]]
grps={'s3d10':s3+[lift6(p) for p in stab0],'s3c5':s3+[lift6(p) for p in c5],'c3d10':c3+[lift6(p) for p in stab0],
 'd10':[lift6(p) for p in stab0],'c5':[lift6(p) for p in c5],'s3':s3,'c3c5':c3+[lift6(p) for p in c5]}
code,grp,out=sys.argv[1:4]
K.DUMP=out
K.solve_km_fast(code+'+'+grp,10,K.rref_masks(codes[code]),grps[grp])
