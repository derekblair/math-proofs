from pathlib import Path
for n in ('union-three.js','union-three-literal.js'):
 p=Path(n);s=p.read_text()
 a='oldF+=O;F+=O||T;'
 assert s.count(a)==1
 p.write_text(s.replace(a,"if(!O&&!T)console.error([qS,z.join(',')].join('\\t'));"+a))
