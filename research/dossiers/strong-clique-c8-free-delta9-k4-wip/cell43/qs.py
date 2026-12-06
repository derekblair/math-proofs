# qs.py: the exp01 Q list (Qs43) with QH data (A, pok), loaded from exp01/sweep43_r6.py's generation code (k4d9 B1 link)
import contextlib, io, json, os, pickle
SRC='/workspace/research/STRC6/k4d9/exp01/sweep43_r6.py'
def load():
    code=open(SRC).read(); code=code[:code.index('all_orbits_43 = collections.defaultdict(list)')]
    g={'__name__':'qs'}
    with contextlib.redirect_stdout(io.StringIO()): exec(compile(code,SRC,'exec'),g)
    out={}
    for name,q,cq,shape in g['Qs43']:
        A,pok=g['qh_analyse_q'](q,cq); out[name]=dict(q=q,cq=[[int(a),int(b)] for a,b in cq],shape=shape,A=A,pok=pok)
    return out
if __name__=='__main__':
    Q=load(); json.dump(Q,open('qs43.json','w'))
    import collections; print(len(Q), collections.Counter(v['shape'] for v in Q.values()))
