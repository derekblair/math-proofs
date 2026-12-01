# Minimal direct C API adapter; no package installation.
from ctypes import CDLL, c_void_p as Ptr, c_uint as UInt, c_int as Int, c_bool as Bool, POINTER, byref
from ctypes.util import find_library
L=CDLL(find_library('z3') or 'libz3.so.4')
def sig(n,ret,args):
 f=getattr(L,'Z3_'+n);f.argtypes=args;f.restype=ret;return f
cfg=sig('mk_config',Ptr,[])
context=sig('mk_context',Ptr,[Ptr])
freecfg=sig('del_config',None,[Ptr])
mk=sig('mk_solver',Ptr,[Ptr])
ref=sig('solver_inc_ref',None,[Ptr,Ptr])
put=sig('solver_assert',None,[Ptr,Ptr,Ptr])
check=sig('solver_check',Int,[Ptr,Ptr])
sym=sig('mk_int_symbol',Ptr,[Ptr,Int])
sort=sig('mk_bool_sort',Ptr,[Ptr])
atom=sig('mk_const',Ptr,[Ptr,Ptr,Ptr])
not_=sig('mk_not',Ptr,[Ptr,Ptr])
any_=sig('mk_or',Ptr,[Ptr,UInt,POINTER(Ptr)])
all_=sig('mk_and',Ptr,[Ptr,UInt,POINTER(Ptr)])
false=sig('mk_false',Ptr,[Ptr])
model=sig('solver_get_model',Ptr,[Ptr,Ptr])
mref=sig('model_inc_ref',None,[Ptr,Ptr])
mfree=sig('model_dec_ref',None,[Ptr,Ptr])
eval_=sig('model_eval',Bool,[Ptr,Ptr,Ptr,Bool,POINTER(Ptr)])
val=sig('get_bool_value',Int,[Ptr,Ptr])
class Sat:
 def __init__(self):
  c=cfg();self.ctx=context(c);freecfg(c);self.s=mk(self.ctx);ref(self.ctx,self.s)
  self.vars={};self.neg={}
 def var(self,x):
  if x not in self.vars:
   self.vars[x]=atom(self.ctx,sym(self.ctx,len(self.vars)),sort(self.ctx))
  return self.vars[x]
 def negated(self,x):
  if x not in self.neg:self.neg[x]=not_(self.ctx,self.var(x))
  return self.neg[x]
 def apply(self,f,ls):return f(self.ctx,len(ls),(Ptr*len(ls))(*ls))
 def add(self,p):put(self.ctx,self.s,p)
 def nogood(self,W):
  self.add(self.apply(any_,[self.negated(x) for x in W]) if W else false(self.ctx))
 def support(self,J,T):
  self.add(self.apply(any_,[self.apply(all_,[self.var((j,f)) for j,f in zip(J,W)]) for W in T]) if T else false(self.ctx))
 def pick(self,D):
  z=check(self.ctx,self.s)
  if z==-1:return None
  assert z==1
  m=model(self.ctx,self.s);mref(self.ctx,m)
  X={}
  for j,D0 in D.items():
   yes=[]
   for a in D0:
    r=Ptr();assert eval_(self.ctx,m,self.var((j,a)),True,byref(r))
    if val(self.ctx,r)==1:yes.append(a)
   assert len(yes)==1;X[j]=yes[0]
  mfree(self.ctx,m)
  return X
