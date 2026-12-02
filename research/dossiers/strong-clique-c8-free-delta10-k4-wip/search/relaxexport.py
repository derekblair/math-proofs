# Capture the exact CP-SAT model built by typecp2.run / typecp.run (no solving) and export it (native, Neon review pending).
import json, sys, typecp2, typecp
from ortools.sat.python import cp_model
class _Cap(Exception): pass
class _FakeSolver:
    def __init__(self): self.parameters=type('P',(),{})()
    def Solve(self,m): raise _Cap(m)
def capture(mod, *a, **k):
    real=cp_model.CpSolver; cp_model.CpSolver=_FakeSolver
    try: mod.run(*a, **k)
    except _Cap as e:
        from ortools.sat import cp_model_pb2
        from google.protobuf import text_format
        pb=cp_model_pb2.CpModelProto(); text_format.Parse(str(e.args[0].Proto()),pb); return pb
    finally: cp_model.CpSolver=real
    raise RuntimeError('model not captured (trivial?)')
def summarize(p):
    import collections
    c=collections.Counter(ct.WhichOneof('constraint') for ct in p.constraints)
    return {'vars':len(p.variables),'int':sum(1 for v in p.variables if list(v.domain)!=[0,1]),'cons':dict(c)}
if __name__=='__main__':
    spec=json.loads(sys.argv[1])
    if spec.get('mod')=='typecp':
        p=capture(typecp,[tuple(e) for e in spec['F']],10,50,nmin=spec.get('nmin'))
    else:
        p=capture(typecp2,spec['u'],[tuple(e) for e in spec['F']],spec['q'],[tuple(e) for e in spec['CQ']],maxconn=spec.get('maxconn',1))
    print(json.dumps(summarize(p)))
    open(spec['out'],'wb').write(p.SerializeToString())
