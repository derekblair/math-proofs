import fs from 'node:fs';
import assert from 'node:assert/strict';

const subsets = (xs,k) => k===0 ? [[]] : xs.flatMap((x,i)=>subsets(xs.slice(i+1),k-1).map(a=>[x,...a]));
const perms = xs => !xs.length ? [[]] : xs.flatMap((a,i)=>perms(xs.filter((_,j)=>j!==i)).map(p=>[a,...p]));
const ix = n => Array.from({length:n},(_,i)=>i);
const pairs = subsets(ix(4),2), P=perms(ix(4));
const vectors=(n,r)=>!n?[[]]:r.flatMap(x=>vectors(n-1,r).map(t=>[x,...t]));
const signs=vectors(4,[-1,0,1]).filter(t=>t.includes(-1)&&t.includes(1));
const key=JSON.stringify;
function signedCompare(a,b) { let i=a.findIndex((x,j)=>x!==b[j]);return i===-1?0:a[i]-b[i]; }
function arcs(s,b) {
  const T=b.flat(), N=4+T.length;
  const H=ix(N).map(()=>Array(N).fill(0));
  pairs.forEach(([a,c],i)=> {if(s[i]) H[s[i]===1?a:c][s[i]===1?c:a]=1;});
  T.forEach((t,i)=>t.forEach((v,j)=>{if(v) H[v===1?i+4:j][v===1?j:i+4]=1;}));
  return H;
}
const compat=(p,q)=>p.some((x,i)=>x===1&&q[i]===-1)&&p.some((x,i)=>x===-1&&q[i]===1);
function valid(a) {
  const H=arcs(...a);
  return pairs.every(([j,k])=>H[j][k]||H[k][j]||
    (H.some((_,i)=>H[j][i]&&H[i][k])&&H.some((_,i)=>H[k][i]&&H[i][j])));
}
const expected=new Set();
for(const s of vectors(6,[-1,0,1])) {
  if(s.filter(x=>x===0).length!==4)continue;
  const E=pairs.filter((_,i)=>s[i]);
  if(new Set(E.flat()).size!==3)continue;
  const H=arcs(s,[[],[]]);
  if(ix(4).some(a=>ix(4).some(b=>ix(4).some(c=>H[a][b]&&H[b][c]&&H[c][a]))))continue;
  if(P.some(p=>signedCompare(pairs.map(([a,b])=>H[p[a]][p[b]]-H[p[b]][p[a]]),s)<0))continue;
  const T=signs.filter(t=>!ix(4).some(a=>ix(4).some(b=>H[a][b]&&t[a]===1&&t[b]===-1)));
  const Ns=T.map(t=>T.flatMap((u,i)=>compat(t,u)?[i]:[]));
  const full=(1n<<BigInt(T.length))-1n, nm=Ns.map(ns=>ns.reduce((a,b)=>a|(1n<<BigInt(b)),0n));
  let seen=new Set([full]);
  for(const n of nm){for(const a of [...seen])seen.add(a&n);}
  for(const a of seen){
    if(a===0n)continue;
    const ixs=m=>ix(T.length).filter(i=>(m&(1n<<BigInt(i)))!==0n);
    const A=ixs(a), b=A.reduce((g,i)=>g&nm[i],full);
    if(a>=b)continue;
    const bl=[A,ixs(b)].map(v=>v.map(i=>T[i]));
    if(!bl.every(t=>ix(4).every(i=>t.some(s=>s[i]!==0))))continue;
    if(valid([s,bl])) expected.add(key([s,bl]));
  }
}
function matrix(s,b) {
 const H=arcs(s,b), n=H.length;
 const inBlock=i=>i<4?-1:i<4+b[0].length?0:1;
 return H.map((row,i)=>row.map((d,j)=>i===j?1:d?3:
  (i>=4&&inBlock(i)===inBlock(j)&&!ix(4).some(k=>H[k][i]&&H[j][k]))?3:0));
}
function frac(x) {
  const r=String(x).split('/'); return [BigInt(r[0]),BigInt(r[1]??1)];
}
const counts={};
for(const line of fs.readFileSync('four.jsonl','utf8').trim().split('\n')){
 const [s,b,tr]=JSON.parse(line);
 assert(expected.delete(key([s,b])));
 const M=[matrix(s,b)]; M.push(M[0].map((_,i)=>M[0].map(a=>a[i])));
 const n=M[0].length, X=ix(n), four=ix(4);
 const W=X.map(i=>X.map(j=>1+2*(i===j)));
 const blocks=[...four.map(i=>[i]),X.filter(i=>i>=4&&i<4+b[0].length),X.filter(i=>i>=4+b[0].length)];
 const stabRows=[...W.slice(0,4)];
 b.forEach((T,i)=>four.forEach(k=>{
  const hits=new Set(blocks[4+i].filter((_,j)=>T[j][k]!==0));
  stabRows.push(X.map(j=>1+2*hits.has(j)));
 }));
 const WU=(q,U)=>{ const seen=new Map; const J=new Set(U);
  for(const i of U){const row=M[q][i].map((a,j)=>J.has(j)?1:a);seen.set(key(row),row);}
  return [...seen.values()].sort(signedCompare);
 };
 const macro=ix(5).flatMap(i=>subsets(ix(6),i+1)).filter(s=>s.length>1||s[0]>=4).map(s=>s.flatMap(i=>blocks[i]));
 function go(R,Z,Y,t) {
  const [kind,sel,kids]=t; counts[kind]=(counts[kind]??0)+1;
  const omit=U=>{assert(!U.some(i=>Y.has(i)));return [R,new Set([...Z,...U]),Y];};
  const choose=i=>{assert(i>=4&&!Z.has(i)&&!Y.has(i));return [R.map((A,q)=>[...A,M[q][i],W[i]]),Z,new Set([...Y,i])];};
  const ad=(q,row)=>[R.map((A,i)=>q===i?[...A,row]:A),Z,Y];
  if(kind==='dual'){
   const [q,lambda]=[sel,kids]; assert(q===0||q===1);
   const A=[...R[q],...M[q].slice(0,4).map(r=>r.map(x=>-x))];
   const f=lambda.map(frac); assert.equal(f.length,A.length);
   assert(f.every(([u,v])=>u>=0n&&v>0n));
   const D=f.reduce((p,[,d])=>p*d,1n), L=f.map(([a,b])=>a*(D/b));
   assert(L.reduce((p,y,i)=>p+(i<A.length-4?y:-y),0n)>=D);
   assert(X.filter(j=>!Z.has(j)).every(j=>L.reduce((p,y,i)=>p+y*BigInt(A[i][j]),0n)<=D));
   return;
  }
  let next=[];
  if(kind==='guard')next=[omit([sel]),choose(sel)];
  else if(kind==='path'){
   const [u,v]=sel;
   assert(X.includes(u)&&X.includes(v)&&u!==v&&Math.min(u,v)<4);
   assert(!Z.has(u)&&!Z.has(v)&&M[0][u][v]===0&&M[0][v][u]===0);
   const witnesses=X.filter(i=>!Z.has(i)&&M[0][u][i]===3&&M[0][i][v]===3);
   assert(witnesses.every(i=>i>=4&&!Y.has(i)));
   next=[...[u,v].filter(i=>!Y.has(i)).map(i=>omit([i])),...witnesses.map(choose)];
  }
  else if(kind==='macro'){ const [q,k]=sel; next=WU(q,macro[k]).map(r=>ad(q,r)); }
  else if(kind==='union'){
   const [q,U]=sel; const complement=X.filter(j=>!U.includes(j));
   assert(U.length>=2&&U.length<n&&U.every((j,i)=>X.includes(j)&&(!i||j>U[i-1])));
   for(const S of [U,complement])if(!S.some(i=>Y.has(i)))next.push(omit(S));
   next.push(...WU(q,U).map(r=>ad(q,r)));
  }else throw Error('unexpected branch');
  assert.equal(next.length,kids.length);
  next.forEach((v,i)=>go(...v,kids[i]));
 }
 go(M.map(A=>[...A.slice(0,4),...stabRows]),new Set,new Set(four),tr);
}
assert.equal(expected.size,0);
assert.equal(counts.dual,7640); assert.equal(counts.guard,11305); assert.equal(counts.path,4226); assert.equal(counts.macro,113); assert.equal(counts.union,122);
console.log('Independent exact check: 58 adjacent-arc four-cut envelopes, 7,640 signed rational leaves.');
