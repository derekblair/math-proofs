'use strict';
const fs=require('node:fs'), path=require('node:path');
const {columns,blocksOf}=require(path.resolve(process.env.TOMAR_SOLVER??'../tomar-triangle-coupled-partial-spreads/solver.js'));
const {check}=require('./guard'),{checkPairs,decide}=require('./pair'), crypto=require('node:crypto');
const seed=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const max=Number(process.argv[3]??1000000);
const {R,n,data}=columns(seed);
const cols=Array.from({length:n},()=>[]);
for(const [i,r] of R.entries())for(const j of r)cols[j].push(i);
const bitmask=p=>p.reduce((a,b)=>a|(1n<<BigInt(b)),0n);
const A=blocksOf(seed,data),F=A.slice(16,28).map(bitmask),D=A.slice(28).map(bitmask);
const comps=[3,5,9], labels=[3,5,6,9,10,12];
const dep=x=>24+2*labels.indexOf(x);
const first=JSON.parse(fs.readFileSync(process.argv[4],'utf8'));
if(first.length!==4||first.some((r,i)=>r.length!==4||r[0]!==i)||[0,1,2,3].some(k=>new Set(first.map(r=>r[k])).size!==4))throw Error('first partition');
const singleton=i=>first[i].map((x,k)=>x+4*k);
const findRow=new Map(data.map((r,i)=>[JSON.stringify(r.points),i]));
const colourRow=p=>{const i=findRow.get(JSON.stringify(p));if(i===undefined||i<432)throw Error('invalid 1111 line');return i;};
const diag=Array.from({length:4},(_,i)=>colourRow(singleton(i)));
const perm=L=>L.length?L.flatMap(x=>perm(L.filter(y=>x!==y)).map(q=>[x,...q])):[[]];
const P=perm([0,1,2,3]), partitions=[];
for(const a of P)for(const b of P)for(const c of P){
 const rows=Array.from({length:4},(_,i)=>[i,a[i],b[i],c[i]]);
 if(rows.every(r=>new Set(r).size===4))partitions.push(rows.map(r=>colourRow(r.map((i,k)=>first[i][k]+4*k))));
}
if(partitions.length!==24)throw Error('Latin partition count');
const maxFixed=k=>{
 const [u,v]=[0,1,2].filter(j=>j!==k),D=[];
 for(const a of [0,1])for(const b of [0,1]){
  const s=[4*u+a,4*u+3-a,4*v+b,4*v+3-b];
  if((s.reduce((z,i)=>z|F[i],0n)&255n)!==255n)continue;
  if(s.some((j,i)=>s.slice(i+1).some(k=>F[j]&F[k])))throw Error('bad maximal diagonal count');
  D.push(s);
 }
 return D;
};
const A0=maxFixed(0),A1=maxFixed(1);
const maxima=A0.flatMap(a=>A1.filter(b=>a.every(x=>!b.includes(x))).map(b=>[a,b]));
const hard=[0,1].map(k=>[...Array(8).keys()].filter(i=>maxima.some(q=>!q[k].includes(i))));
if(!maxima.length)throw Error('empty double-max fibre');
const universe=((1n<<40n)-1n)^bitmask([dep(9),dep(9)+1,dep(6),dep(6)+1,36,37,38,39]);
let budget=0,nodes=0,terminal=0,coverStates=0,hit=null,done=0, pr=[];
const extTrace=new Set();
const cache=new Map(), stamp=crypto.createHash('sha256');
let calls=0,rejected=0,guardNodes=0;
const maxGuard=Number(process.env.TOMAR_MAX_SUPPORT_NODES??4000000);
function geom(rows, f, g, idx,B,third){
 const id=rows.slice().sort((a,b)=>a-b).join(',');
 if(process.env.TOMAR_EXTERIORS&&!extTrace.has(id)){
  extTrace.add(id);
  const literal=rows.map(i=>data[i]);
  fs.appendFileSync(process.env.TOMAR_EXTERIORS,JSON.stringify({i:0,status:'exterior',lines:literal})+'\n');
 }
 for(const [a0,a1] of maxima){
  if(f!==null&&(diag.includes(g)?a0:a1).includes(f))continue;
  const key=a0.join(',')+':'+id;
  if(!cache.has(key)){
   const z=check(A,rows,{a0,a1,P:diag,Q:B});guardNodes+=z.nodes;calls++;
   cache.set(key,z);stamp.update(key+'	'+JSON.stringify(z)+'\n');
   if(guardNodes>maxGuard)throw Error('FIBRE-BUDGET');
  }
  if(cache.get(key).kind==='unsupported')continue;
  if(process.env.TOMAR_PAIR!=='1')return false;
  const cacheFirst=key+'-pairs';
  if(!cache.has(cacheFirst)){
   const q=checkPairs(A,rows,{a0,a1,P:diag,Q:B});
   guardNodes+=q.nodes;calls++;cache.set(cacheFirst,q);stamp.update(cacheFirst+'\t'+JSON.stringify(q)+'\n');
  }
  if(cache.get(cacheFirst).kind==='pair-infeasible')continue;
  const cacheThird=cacheFirst+':'+[f,g,...third].join(',');
  if(!cache.has(cacheThird)){
   const ext=[...A.slice(0,28),...rows.map(i=>A[28+i])].map(bitmask);
   const special=[...(f===null?[]:[F[f],D[g]]),...third.map(i=>D[i])];
   if(special.length!==8)throw Error('fixed third extent');
   let result={kind:'third-unresolved'};
   for(const l of [9,6]){
    const z=decide(ext,special,l,650000);
    guardNodes+=z.steps;calls++;
    if(z.kind==='no-pair'){result=z;break;}
   }
   cache.set(cacheThird,result);stamp.update(cacheThird+'\t'+JSON.stringify(result)+'\n');
  }
  if(guardNodes>maxGuard)throw Error('FIBRE-BUDGET');
  if(cache.get(cacheThird).kind!=='no-pair')return false;
 }
 rejected++;return true;
}
const geomStats=()=>({calls,rejected,guardNodes,supportSHA:stamp.copy().digest('hex')});
function spend(){if(++budget>max)throw Error('FIBRE-BUDGET');}
const allowedByDepth=Array.from({length:12},(_,i)=>data.flatMap((l,j)=>l.kind==='0112'&&A[j+28][1]===24+i?[j]:[]));
function dlx(fixed,completion){
 const active=new Uint8Array(R.length).fill(1),hitCol=new Uint8Array(n),size=Int16Array.from(cols,r=>r.length);
 const used=[];
 function take(r){
  if(!active[r])return null;
  const disabled=[];
  for(const c of R[r]){
    if(hitCol[c])throw Error('repeat col');
    hitCol[c]=1;
    for(const j of cols[c])if(active[j]){
     active[j]=0;disabled.push(j);for(const k of R[j])size[k]--;
    }
  }
  used.push(r);return disabled;
 }
 function untake(r,rows){
   used.pop();
   for(const j of rows){active[j]=1;for(const c of R[j])size[c]++;}
   for(const c of R[r])hitCol[c]=0;
 }
 for(const r of fixed)if(take(r)===null)return false;
 for(let r=432;r<688;r++)if(active[r]){active[r]=0;for(const x of R[r])size[x]--;}
 function visit(){
  spend();nodes++;
  let j=-1,m=32767;
  for(let i=0;i<n;i++)if(!hitCol[i]&&size[i]<m){m=size[i];j=i;if(!m)return false;}
  if(j===-1){terminal++;return completion(used);}
  for(const r of cols[j])if(active[r]){
   const x=take(r),x0=visit();untake(r,x);if(x0)return true;
  }
  return false;
 }
 return visit();
}
function processPart(B, idx) {
 const fixed=[...diag,...B], E=new Set(fixed.flatMap(i=>R[i]));
 if(E.size!==48)throw Error('singleton repeated pair');
 const allowed=allowedByDepth.map(A=>A.filter(r=>R[r].every(i=>!E.has(i))));
 let own=0;
 for(const [f,g] of [[null,null],...[diag,B].flatMap((q,k)=>q.flatMap(g=>hard[k].map(f=>[f,g])))]){
  const msk=(f===null?0n:F[f])|(g===null?0n:D[g]);
  const target=universe^msk;
  if(msk&~universe)throw Error('bad fixed target');
  const sides=[[3,12],[5,10]].map(p=>p.flatMap(j=>[dep(j),dep(j)+1]));
  function enumHalf(S) {
   const q=S.filter(i=>target>>BigInt(i)&1n);
   const rows=[];
   function rec(k,mask,list) {
    spend();
    if(k===q.length){rows.push([mask,list.slice()]);return;}
    for(const r of allowed[q[k]-24])if(!(D[r]&~target)&&!(D[r]&mask)){
     list.push(r);rec(k+1,mask|D[r],list);list.pop();
    }
   }
   rec(0,0n,[]);return rows;
  }
  const x=enumHalf(sides[0]), y=enumHalf(sides[1]), I=new Map();
  for(const [m,rs] of x){if(!I.has(m))I.set(m,[]);I.get(m).push(rs);}
  for(const [m,rs] of y)for(const qs of I.get(target^m)??[]){
   spend();
   const choice=[...rs,...qs];
   if(choice.length!==(f===null?8:6))throw Error('third spread bits');
   coverStates++;own++;
   if(dlx([...fixed,...choice], rows=>{if(geom(rows,f,g,idx,B,choice))return false;hit={partition:idx,thirdFixed:f,thirdSingleton:g===null?null:data[g],choice:choice.map(i=>data[i]),lines:rows.map(i=>data[i])};return true;}))return own;
  }
 }
 return own;
}
try{
 for(let b=0;b<partitions.length;b++){
  const k=processPart(partitions[b],b);pr.push(k);done++;if(hit)break;
 }
 console.log(JSON.stringify({status:hit?'unresolved-support-witness':'excluded',partitions:partitions.length,done,firstFixed:A0,secondFixed:A1,hard,coverStates,nodes,budget,terminal,...geomStats(),perPartition:pr,hit}));
}catch(e){
 if(e.message!=='FIBRE-BUDGET')throw e;
 console.log(JSON.stringify({status:'budget',partitions:partitions.length,done,firstFixed:A0,secondFixed:A1,hard,coverStates,nodes,budget,terminal,...geomStats(),perPartition:pr}));
}
