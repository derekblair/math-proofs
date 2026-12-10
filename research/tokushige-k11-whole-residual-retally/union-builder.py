from pathlib import Path
import sys
base=Path(sys.argv[1])
newbase=Path(sys.argv[2])
prefix='for(const a of fs.readFileSync(process.argv[2]'
for a in ('three','three-literal'):
 old=(base/('orthogonal'+('-literal' if a.endswith('literal') else '')+'.js')).read_text().split(prefix)[0]
 new=(newbase/(a+'.js')).read_text()
 s='const oldTest=(()=>{\n'+old+'return accepts;\n})();\n'+new
 s=s.replace("for(const a of fs.readFileSync(process.argv[2]", """const oldInputs=new Map(fs.readFileSync(process.env.ORTHOGONAL,'utf8').trim().split('\\n').map(l=>{const [q,w,P]=l.split('\\t');return [q,P.split(';').map(z=>z.split(',').map(Number))];}));
for(const a of fs.readFileSync(process.argv[2]""")
 s=s.replace('let N=0,old=0,F=0;', 'let N=0,old=0,F=0,only=0,both=0,newMiss=0;')
 s=s.replace('F+=accepts(q,x,pref);return;', '''const O=oldTest(q,x,oldInputs.get(qS)),T=accepts(q,x,pref);
 oldF+=O;F+=O||T;only+=T&&!O;both+=O&&T;newMiss+=!T;return;''').replace('newMiss=0;','newMiss=0,oldF=0;')
 s=s.replace('[qS,w,N,old,F,pref.length,cache.size]', '[qS,w,N,old,oldF,F,only,both,newMiss,pref.length]')
 Path('union-'+a+'.js').write_text(s)
