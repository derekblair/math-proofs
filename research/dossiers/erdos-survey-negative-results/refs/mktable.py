import yaml,re,os,json
d=yaml.safe_load(open('erdosproblems/data/problems.yaml'))
out=[]
for p in d:
  s=p['status']['state']
  if s not in ('open','falsifiable','verifiable','decidable'): continue
  n=p['number']; f=f'fc/FormalConjectures/ErdosProblems/{n}.lean'
  doc=''
  if os.path.exists(f):
    t=open(f).read()
    m=re.findall(r'/--(.*?)-/',t,re.S)
    doc=' || '.join(x.strip().replace('\n',' ') for x in m[:2])
  out.append(dict(n=n,s=s,prize=p.get('prize'),posts=(p.get('forum') or {}).get('posts',0),tags=p.get('tags'),lu=p['status'].get('last_update'),doc=doc[:600]))
json.dump(out,open('open_table.json','w'),indent=0)
print(len(out))
