import sys
def get(path):
 out={}
 for ln in open(path):
  if ' centered ' in ln:k=int(ln.split()[0]);out[k]=[]
  else:out[k].append(ln)
 return out
x,y=map(get,sys.argv[1:])
assert len(x)==5 and all(x[k]==y[k] for k in x)
print('independent maximal-run wheels agree at center degrees 5,6,7,9,10')
