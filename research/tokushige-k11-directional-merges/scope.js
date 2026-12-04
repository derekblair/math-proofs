// Args: earlier conditional-shapes.tsv, SAFE-NEW.tsv, known.py stdout, joint NEW.log.
const fs=require('node:fs'),read=p=>fs.readFileSync(p,'utf8').trim().split('\n');
const inputs=process.argv.slice(2).map(read);
const [cond,fresh,known,jl]=inputs;
const safe=new Set(fresh.map(l=>l.split('\t')[0]));
for(const l of cond){const [ok,M,B,k,...q]=l.trim().split(/\s+/).map(Number);if(ok&&B<M)safe.add(q.join());}
const full=new Set(known.filter(x=>x.startsWith('known ')).map(x=>x.trim().split(/\s+/).slice(2).join(',')));
const joint=new Map(jl.filter(l=>/^[0-9]/.test(l)).map(l=>{const [q,o,n,m,p]=l.split('\t');return[q.slice(0,-1),+n]}));
const f=[1];for(let i=1;i<=9;i++)f.push(f.at(-1)*i);
function mass(q){const d={};for(const n of q)d[n]=(d[n]??0)+1;return f[9]/f[9-q.length]/Object.values(d).reduce((x,y)=>x*f[y],1)}
let out=[],raw=0,overlap=0,already=0,univ=0,good=0,shapes=0,all=0;
function gen(q,n,k){if(!n){shapes++;all+=mass(q);if(full.has(q.join())){univ+=mass(q);return;}if(q[0]!==1)return;
 for(let j=1;j<q.length;j++){const r=q.filter((_,k)=>k!==0&&k!==j).concat(q[j]+1).sort((a,b)=>a-b);if(!safe.has(r.join()))continue;
  const m=mass(q),v=joint.get(q.join())??0;raw+=m;overlap+=v;if(v===m)already++;else out.push([q,r,m,v,m-v]);break;}
 return}
 if(q.length===9)return;for(let i=k;i<=n;i++)gen([...q,i],n-i,i)
}
gen([],34,1);
const J=[...joint.values()].reduce((a,b)=>a+b,0);
const got=[safe.size,full.size,joint.size,shapes,all,univ,J,out.length,already,raw,overlap,raw-overlap,univ+J+raw-overlap];
const want=[626,1423,1118,5708,118030185,48729159,12873330,775,2,18866736,3084354,15782382,77384871];
if(got.join()!==want.join())throw Error(got.join());
for(const [q,r,m,v,delta] of out)console.log([q.join(),r.join(),m,v,delta].join('\t'));
console.log('SUMMARY',got.join(' '));
