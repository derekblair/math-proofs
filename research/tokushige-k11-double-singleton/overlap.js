
function vec(i){return [0,Math.floor(i/3),i%3]}
function cert(res, grp){
 let n=grp.flat().reduce((a,b)=>a+b[1],0), a=res.reduce((a,b)=>a+b,0);
 let q=(a+n-1)/3, L=Array.from({length:9},(_,i)=>q-Math.floor(i/3)),U=Array.from({length:9},(_,i)=>q+1+Math.floor(i/3));
 // After constant quotient removal, candidate total dimension is a+n.

 let slots=res.map((r,i)=>[r,vec(i)]).filter(x=>x[0]);
 const moves=slots.map(([r,v])=>[0,1,2].map(p=>[0,1,2].flatMap(row=>Array.from({length:r},(_,k)=>3*row+(p+k+3-v[row])%3))));
 for(let phase=0;phase<3**grp.length;phase++){
  let lo=Array(9).fill(0),hi=Array(9).fill(0);
  for(let j=0;j<grp.length;j++){
   let g=grp[j],m=g.reduce((a,b)=>a+b[1],0),b=Math.floor(m/3),rr=m%3,p=Math.floor(phase/3**j)%3;
   let z=Array.from({length:3},()=>[0,0,0]);for(let [i,x] of g){let v=vec(i);v.forEach((c,k)=>z[k][c]+=x);}
   let H=[0,1,2].map(c=>b+(Number((c-p+3)%3<rr)));
   for(let row=0;row<3;row++)for(let c=0;c<3;c++){let F=z[row].map((e,s)=>[e,H[(s+c)%3]]);lo[row*3+c]+=Math.max(0,...F.map(([x,y])=>x+y-m));hi[row*3+c]+=F.reduce((v,[x,y])=>v+Math.min(x,y),0);}
  }
  function rec(j){
   if(j===slots.length)return lo.every((x,i)=>x>=L[i]);
   for(let vs of moves[j]){for(let k of vs)lo[k]++,hi[k]++;
     let pass=hi.every((x,i)=>x<=U[i])&&rec(j+1);
     for(let k of vs)lo[k]--,hi[k]--;
     if(pass)return true;
   }
   return false;
  }
  if(hi.every((x,i)=>x<=U[i])&&rec(0))return true;
 }
 return false;
}

function jointPlans(q,safe){
 const nz=(1<<q.length)-1,R=q.reduce((s,x)=>s+x%3,0), candidates=[], out=[];
 for(let i=1;i<=nz;i++){let js=q.map((_,j)=>j).filter(j=>i>>j&1);if(js.length<2)continue;
 let n=js.reduce((a,j)=>a+q[j],0),h=n-Math.max(...js.map(j=>q[j])),r=js.reduce((a,j)=>a+q[j]%3,0);
 if(n%3===0&&h<=3)candidates.push({i,n,h,r,js});}
 function rec(k,used,h,r,bs){
 if(bs.length){let target=q.filter((_,j)=>!(used>>j&1)).concat(bs.map(x=>x.n)).sort((a,b)=>a-b);if(safe.has(target.join()))out.push({r,bs});}
 for(let j=k;j<candidates.length;j++){let x=candidates[j];if(h+x.h<=3&&!(x.i&used))rec(j+1,used|x.i,h+x.h,r-x.r,bs.concat(x));}
 }
 rec(0,0,0,R,[]);
 return out;
}
function jointAccept(m,x,ps){
 for(let {r,bs} of ps){let dr=0,dc=0;
  for(let b of bs){let R=[0,0,0],C=[0,0,0];for(let i of b.js){R[Math.floor(x[i]/3)]+=m[i];C[x[i]%3]+=m[i];}
    dr+=b.n-Math.max(...R);dc+=b.n-Math.max(...C);
    if(dr>1||dc>2)break;
  }
  if(dr<=1&&dc<=2&&(dr===0||dc<=1||r!==4))return true;
 }
 return false;
}

const cache=new Map();
const pivotK=k=>k<2?1:2+(k-2)%3;
let calls=0;
function checkCached(x, m, g){
 const [a,b,i,j]=g;
 function test(ai,bi){
  calls++;
  const arms=[[x[a],x[ai],pivotK(m[ai])],[x[b],x[bi],pivotK(m[bi])]];
  for(const g of arms)if(g[2]===1&&g[0]>g[1])[g[0],g[1]]=[g[1],g[0]];
  arms.sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]);
  let res=Array(9).fill(0);
  for(let k=0;k<9;k++)if(k!==a&&k!==b&&k!==i&&k!==j)res[x[k]]=m[k]%3;
  const key=res.join('')+';'+arms.map(x=>x.join('')).join('');
  if(cache.has(key))return cache.get(key);
  const good=cert(res,arms.map(([a,b,k])=>[[a,1],[b,k]]));cache.set(key,good);return good;
 }
 return test(i,j)||test(j,i);
}
function scout([q,d,v,ops,mass]){
 let prior=jointPlans(q,safe),old=0,intersection=0; let m=q.concat(Array(9-q.length).fill(0)), x=[0],used=1,total=0,yes=0,fail=null;
 function visit(i){
  if(i===9){ // half of the assignments fixing slot 0 at origin, via common negation.
    if(x[1] > ((3-Math.floor(x[1]/3))%3)*3 + (3-x[1]%3)%3)return;
    total++;
    let J=jointAccept(m,x,prior), D=ops.some(p=>checkCached(x,m,p));old+=J;intersection+=(J&&D);if(D)yes++;else fail=fail??x.slice();
    return;
  }
  for(let a=1;a<=8;a++)if(!(used>>a&1)){x[i]=a;used^=1<<a;visit(i+1);used^=1<<a;}
 }
 visit(1);if(total!==20160)throw Error('orbits');
 if((yes*mass)%total!==0)throw Error('weighted integrality');
 if(old*mass/total!==v)throw Error('prior count mismatch');return {q,d,v,total,yes,labels:yes*mass/total,overlap:intersection*mass/total,net:(yes-intersection)*mass/total,fail,ops:ops.length,cache:cache.size,calls};
}

const fs=require('node:fs');
const [knownPath,jointPath,groupPath,ledgerA,ledgerB]=process.argv.slice(2);
const safe=new Set(),covered=new Set(),joint=new Map();
for(const line of fs.readFileSync(knownPath,'utf8').trim().split('\n'))if(line.startsWith('known ')){
 const [_,tag,...s]=line.trim().split(/\s+/); covered.add(s.join()); if(tag==='0')safe.add(s.join());
}
for(const line of fs.readFileSync(jointPath,'utf8').trim().split('\n'))if(/^[0-9]/.test(line)){
 const [q,_,n]=line.split('\t');joint.set(q.slice(0,-1),Number(n));
}
if(covered.size!==1423||safe.size!==626||joint.size!==1118||[...joint.values()].reduce((a,b)=>a+b,0)!==12873330)throw Error('pinned input roster');
let f=[1];for(let i=1;i<=9;i++)f.push(f.at(-1)*i);
function mass(q){const d={};for(const n of q)d[n]=(d[n]??0)+1;return f[9]/f[9-q.length]/Object.values(d).reduce((a,b)=>a*f[b],1)}
let todo=[],rest=0,noPlans=0;
function gen(q,n,k){
 if(!n){
  if(covered.has(q.join()))return;
  if(q[0]===1&&q.some((v,j)=>j!==0&&safe.has(q.filter((_,i)=>i!==0&&i!==j).concat(v+1).sort((a,b)=>a-b).join())))return;
  let v=joint.get(q.join())??0,m=mass(q),d=m-v;rest+=d;if(!d)return;
  const ops=[];
  for(let a=0;a<q.length;a++)if(q[a]===1)for(let b=a+1;b<q.length;b++)if(q[b]===1)
   for(let i=0;i<q.length;i++)if(i!==a&&i!==b)for(let j=i+1;j<q.length;j++)if(j!==a&&j!==b){
    const r=q.filter((_,k)=>![a,b,i,j].includes(k)).concat(q[i]+1,q[j]+1).sort((a,b)=>a-b);
    if(safe.has(r.join()))ops.push([a,b,i,j]);
   }
  if(ops.length)todo.push([q,d,v,ops,m]);else noPlans+=d;
  return;
 }
 if(q.length===9)return;
 for(let i=k;i<=n;i++)gen([...q,i],n-i,i);
}
gen([],34,1);
todo.sort((a,b)=>b[1]-a[1]||(a[0].join()<b[0].join()?-1:1));
if(todo.length!==741||rest!==40645314||noPlans!==34267383)throw Error('candidate roster');

function groupPlans(q,cl){
 let out=[],R=q.reduce((a,b)=>a+b%3,0);
 for(let a=0;a<q.length;a++)for(let b=a+1;b<q.length;b++){
  let v=q[a],w=q[b];
  if(!((v===2&&w>=2)||(v===3&&(w===3||w===4))))continue;
  const tar=q.filter((_,i)=>i!==a&&i!==b).concat(v+w).sort((a,b)=>a-b);
  if(cl.has(tar.join()))out.push([a,b,v===2&&w===2,R!==10]);
 }
 return out;
}
function groupAccept(x,ps){
 return ps.some(([a,b,t,r])=>Math.floor(x[a]/3)===Math.floor(x[b]/3)||(t&&(r||x[a]%3===x[b]%3)));
}
const scoutOverlap=(()=>{

const cache=new Map();
const pivotK=k=>k<2?1:2+(k-2)%3;
let calls=0;
function checkCached(x, m, g){
 const [a,b,i,j]=g;
 function test(ai,bi){
  calls++;
  const arms=[[x[a],x[ai],pivotK(m[ai])],[x[b],x[bi],pivotK(m[bi])]];
  for(const g of arms)if(g[2]===1&&g[0]>g[1])[g[0],g[1]]=[g[1],g[0]];
  arms.sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]);
  let res=Array(9).fill(0);
  for(let k=0;k<9;k++)if(k!==a&&k!==b&&k!==i&&k!==j)res[x[k]]=m[k]%3;
  const key=res.join('')+';'+arms.map(x=>x.join('')).join('');
  if(cache.has(key))return cache.get(key);
  const good=cert(res,arms.map(([a,b,k])=>[[a,1],[b,k]]));cache.set(key,good);return good;
 }
 return test(i,j)||test(j,i);
}
function scout([q,d,v,ops,mass]){
 let prior=jointPlans(q,safe),old=0,intersection=0,groupOnly=0,same=0,Gplans=groupPlans(q,cl); let m=q.concat(Array(9-q.length).fill(0)), x=[0],used=1,total=0,yes=0,fail=null;
 function visit(i){
  if(i===9){ // half of the assignments fixing slot 0 at origin, via common negation.
    if(x[1] > ((3-Math.floor(x[1]/3))%3)*3 + (3-x[1]%3)%3)return;
    total++;
    let J=jointAccept(m,x,prior), D=ops.some(p=>checkCached(x,m,p)), G=groupAccept(x,Gplans);old+=J;intersection+=(J&&D);groupOnly+=(!J&&G);same+=(!J&&G&&D);if(D)yes++;else fail=fail??x.slice();
    return;
  }
  for(let a=1;a<=8;a++)if(!(used>>a&1)){x[i]=a;used^=1<<a;visit(i+1);used^=1<<a;}
 }
 visit(1);if(total!==20160)throw Error('orbits');
 if((yes*mass)%total!==0)throw Error('weighted integrality');
 if(old*mass/total!==v)throw Error('prior count mismatch');return {q,d,v,total,yes,labels:yes*mass/total,overlap:intersection*mass/total,net:(yes-intersection)*mass/total,group:groupOnly*mass/total,groupIntersect:same*mass/total,netAfter:(yes-intersection-same)*mass/total,fail,ops:ops.length,cache:cache.size,calls};
}
return scout;
})();

const cl=new Set();
for(const S of safe){
 const a=S.split(',').map(Number).reverse(), seen=new Set();
 function rec(i,v){
  if(i===a.length){cl.add(v.join());return;}
  const key=i+';'+v.join();if(seen.has(key))return;seen.add(key);
  const w=a[i];rec(i+1,v.concat(w).sort((a,b)=>a-b));
  for(let j=0;j<v.length;j++){if(j&&v[j]===v[j-1])continue;const q=v.slice();q[j]+=w;rec(i+1,q.sort((a,b)=>a-b));}
 }
 rec(0,[]);
}
const groupLedger=new Map();
for(const line of fs.readFileSync(groupPath,'utf8').trim().split('\n'))if(/^\d/.test(line)){
 const [q,_,v,d]=line.split('\t');if(groupLedger.has(q.slice(0,-1)))throw Error('duplicate group row');
 groupLedger.set(q.slice(0,-1),[+v,+d]);
}
if(cl.size!==2530||groupLedger.size!==411||[...groupLedger.values()].reduce((a,b)=>a+b[0],0)!==5471307)throw Error('group roster');
const ledger=new Map();
for(const path of [ledgerA,ledgerB])for(const line of fs.readFileSync(path,'utf8').trim().split('\n'))if(/^\d/.test(line)){
 const [ix,q,d,j,nops,N,passes,raw,prior,net,fail,flag]=line.split('\t'), i=+ix;
 if(ledger.has(i)||todo[i][0].join()!==q||todo[i][1]!==+d||todo[i][2]!==+j||todo[i][3].length!==+nops||+raw-+prior!==+net)throw Error('double row '+line);
 const shape=todo[i][0],independentFlag=!(cl.has(q)||(shape[0]===1&&shape.some((v,j)=>j!==0&&cl.has(shape.filter((_,i)=>i!==0&&i!==j).concat(v+1).sort((a,b)=>a-b).join()))));
 if(independentFlag!==(flag==='1'))throw Error('coarsening flag');
 ledger.set(i,[q,+net,independentFlag]);
}
if(ledger.size!==741)throw Error('ledger coverage');
let relevant=0,priorNet=0,totalIntersect=0,both=[];
for(const [i,[q,net,flag]] of ledger){
 if(!flag)continue;
 relevant++;priorNet+=net;
 if(!net||!groupLedger.has(q))continue;
 const [old,pending]=groupLedger.get(q);
 const r=scoutOverlap(todo[i]);
 if(r.d!==pending||r.net!==net||r.group!==old)throw Error('replay mismatch '+i);
 totalIntersect+=r.groupIntersect;
 both.push([i,r.q.join(),r.d,r.net,r.group,r.groupIntersect,r.netAfter]);
}
if(relevant!==430||priorNet!==1708191||both.length!==2||totalIntersect!==6318)throw Error('summary');
for(const r of both)console.log(r.join('\t'));
console.log('SUMMARY',relevant,priorNet,totalIntersect,priorNet-totalIntersect,112557726+priorNet-totalIntersect);
