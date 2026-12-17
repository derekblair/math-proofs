import sys,re,html
for n in sys.argv[1:]:
  t=open(f'forum/thread_{n}.html').read()
  t=re.sub(r'<script.*?</script>|<style.*?</style>','',t,flags=re.S)
  t=html.unescape(re.sub(r'<[^>]+>',' ',t)); t=re.sub(r'\s+',' ',t)
  i=t.find('Order by oldest'); j=t.find('All comments are the responsibility')
  print('#',n,':',t[i+80:j][:2500]);print('======')
