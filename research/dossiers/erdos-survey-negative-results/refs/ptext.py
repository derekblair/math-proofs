import sys,re,html,os
for n in sys.argv[1:]:
  p=f'pages/{n}.html'
  if not os.path.exists(p): print(n,'not fetched'); continue
  t=open(p).read()
  t=re.sub(r'<script.*?</script>|<style.*?</style>','',t,flags=re.S)
  t=html.unescape(re.sub(r'<[^>]+>',' ',t)); t=re.sub(r'\s+',' ',t)
  a=t.find('Random')+6; b=t.find('When referring'); r=t.find('Reactions')
  print(n, t[a:b][:2000], '| R:', t[r+9:r+330]); print('-----')
