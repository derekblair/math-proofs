"""Lossless replay compression modulo positive rescaling of affine rows."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,lcm
from collections import defaultdict

@lru_cache(maxsize=120000)
def primitive(v):
    l=lcm(*(x.denominator for x in v))
    ints=tuple(int(x*l) for x in v)
    g=gcd(*ints) or 1
    return tuple(x//g for x in ints),F(g,l)

class Encoder:
    def __init__(self):
        self.rows=[];self.lookup={}
        self.proofs=[];self.keys={}
        self.tape=[]
    def record(self, rows, sparse):
        if sparse is None:
            self.tape.append(-1);return
        vals=defaultdict(F)
        for i,y in sparse:
            row,scale=primitive(rows[i])
            if row not in self.lookup:
                self.lookup[row]=len(self.rows);self.rows.append(row)
            vals[self.lookup[row]]+=F(y)*scale
        key=tuple(sorted(vals))
        if key not in self.keys:
            self.keys[key]=len(self.proofs)
            # The strict linear margin is homogeneous in multipliers.
            # Round a normalized positive witness to small integers, but
            # use it only after an exact margin computation succeeds.
            norm=max(vals.values())
            for bits in (6,9,12,16,24,32,48,64):
                w=[max(0,round(vals[i]*(1<<bits)/norm)) for i in key]
                c=[sum(v*self.rows[i][j] for i,v in zip(key,w)) for j in range(7)]
                if sum(min(0,x) for x in c[:6])+c[6]>0:
                    g=gcd(*w)
                    self.proofs.append([(i,v//g) for i,v in zip(key,w) if v])
                    break
            else:
                self.proofs.append([(i,str(vals[i])) for i in key])
        self.tape.append(self.keys[key])
    def doc(self, threshold):
        return {'mode':'affine-support-v1','threshold':str(threshold),
                'rows':self.rows,'proofs':self.proofs,'tape':self.tape}

class Decoder:
    def __init__(self,doc):
        assert doc['mode']=='affine-support-v1'
        self.rows=[tuple(a) for a in doc['rows']]
        assert len(set(self.rows))==len(self.rows)
        assert all(len(a)==7 and all(type(x)==int for x in a) and (gcd(*a) or 1)==1
                   for a in self.rows)
        self.which={a:i for i,a in enumerate(self.rows)}
        self.proofs=[]
        for proof in doc['proofs']:
            proof=[(i,F(y)) for i,y in proof]
            assert proof and all(0<=i<len(self.rows) and v>0
                                 for i,v in proof)
            coeff=[sum(v*self.rows[i][j] for i,v in proof) for j in range(7)]
            assert sum(min(0,z) for z in coeff[:6])+coeff[6]>0
            self.proofs.append(frozenset(i for i,v in proof))
        self.tape=doc['tape']
        assert all(type(i)==int and -1<=i<len(self.proofs) for i in self.tape)
        self.idx=0
    def query(self, rows):
        i=self.tape[self.idx];self.idx+=1
        if i<0:return False
        used={self.which.get(primitive(r)[0],-1) for r in rows}
        assert self.proofs[i]<=used,(self.idx,i,'support does not occur on branch')
        return True
