import ctypes as C
import os
L=C.CDLL(os.getenv('Z3_LIB','libz3.so.4'))
P=C.c_void_p
from ctypes import c_char_p as S,c_int as I
def bind(n,ret,*args):
 f=getattr(L,n); f.restype=ret; f.argtypes=list(args);return f
cfg=bind('Z3_mk_config',P); param=bind('Z3_set_param_value',None,P,S,S)
ctx=bind('Z3_mk_context',P,P); delcfg=bind('Z3_del_config',None,P)
solver=bind('Z3_mk_solver',P,P); qsolver=bind('Z3_mk_solver_for_logic',P,P,P); symbol=bind('Z3_mk_string_symbol',P,P,S); inc=bind('Z3_solver_inc_ref',None,P,P)
load=bind('Z3_solver_from_string',None,P,P,S)
check=bind('Z3_solver_check',I,P,P); reason=bind('Z3_solver_get_reason_unknown',S,P,P)
model=bind('Z3_solver_get_model',P,P,P); fmt=bind('Z3_model_to_string',S,P,P)
stats=bind('Z3_solver_get_statistics',P,P,P); stfmt=bind('Z3_stats_to_string',S,P,P)
class Z:
 def __init__(self, ms=90000):
  c=cfg()
  param(c,b'timeout',str(ms).encode())
  self.ctx=ctx(c); delcfg(c);self.sol=qsolver(self.ctx,symbol(self.ctx,b'QF_FD')) if os.getenv('FD')=='1' else solver(self.ctx);inc(self.ctx,self.sol)
 def load(self,s):load(self.ctx,self.sol,s.encode())
 def solve(self):
  r=check(self.ctx,self.sol)
  return r,fmt(self.ctx,model(self.ctx,self.sol)).decode() if r==1 else reason(self.ctx,self.sol).decode() if r==0 else ''
 def stats(self):return stfmt(self.ctx,stats(self.ctx,self.sol)).decode()
if __name__=='__main__':
 s=Z(5000);s.load('(declare-const a Bool) (declare-const b Bool) (assert ((_ pbeq 1 1 1) a b))')
 print(s.solve())
