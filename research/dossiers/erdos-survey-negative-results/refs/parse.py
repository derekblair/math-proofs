import re,html,os,json
T={r['n']:r for r in json.load(open('open_table.json'))}
rows=[]
for f in os.listdir('pages'):
  n=f[:-5]; t=open('pages/'+f).read()
  t=re.sub(r'<script.*?</script>|<style.*?</style>','',t,flags=re.S)
  t=html.unescape(re.sub(r'<[^>]+>',' ',t)); t=re.sub(r'\s+',' ',t)
  a=t.find('Random')+6; b=t.find('Proof expositions')
  c=re.search(r'Comments \((\d+)\)',t); p=re.search(r'Proof claims \((\d+)\)',t)
  w=re.search(r'Currently working on (.*?) Looks difficult',t)
  le=re.search(r'last edited (\d+ \w+ \d+)',t)
  wk=0 if not w or w.group(1).strip()=='None' else len(w.group(1).split(','))
  rows.append(dict(n=n,st=T.get(n,{}).get('s'),com=int(c.group(1)) if c else -1,claims=int(p.group(1)) if p else -1,work=wk,edited=le.group(1) if le else '',text=t[a:b]))
json.dump(rows,open('parsed.json','w'))
print(len(rows))
