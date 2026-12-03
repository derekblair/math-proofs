'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),dir=process.argv[2];
const p=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const pos=m=>{const a=[];for(;m;m&=m-1)a.push(31-Math.clz32(m&-m));return a;};
const A=f=>JSON.parse(fs.readFileSync(dir+'/ATLAS-'+f+'.log')).types.filter(t=>t.maxThreshold==='inf'||t.maxThreshold>(f===8?6:2)).map(t=>t.adj);
const W=A(8).filter(w=>w.every(x=>p(x)===3));assert.equal(W.length,1);
const w=W[0], T=A(10).filter(W=>!W.some((x,i)=>p(x)===4&&W.some((y,j)=>j>i&&p(y)===4&&p(x&y)>=3))).filter(W=>{
 const h=W.map((x,i)=>p(x)===4?i:-1).filter(i=>i>=0);
 return h.length===2&&W.every(x=>p(x)!==2)&&(W[h[0]]>>h[1]&1);
});
assert.equal(T.length,5);
function perms(a){return a.length?a.flatMap(x=>perms(a.filter(y=>y!==x)).map(v=>[x,...v])):[[]];}
const group=(a,b)=>a+b===1?[3,4,5]:a+b===2?[6,7,8]:[9,10,11];
const own=i=>[12+2*i,13+2*i];
const B=Array(18).fill(0),N=B.map((_,i)=>1<<i);
function set(A,N,x,y,b){
 const v=b?N:A;if(v[x]>>y&1)return false;
 if(b){A[x]|=1<<y;A[y]|=1<<x;}else{N[x]|=1<<y;N[y]|=1<<x;}
 return true;
}
for(let i=0;i<3;i++)for(let j=i+1;j<18;j++)assert(set(B,N,i,j,Number(j<3||own(i).includes(j)||[0,1,2].some(k=>k!==i&&group(i,k).includes(j)))));
function feasible(A,N){
 for(let i=0;i<18;i++)if(p(A[i])>(i<3?10:8))return false;
 for(let i=0;i<18;i++)for(const j of pos(A[i]&~((1<<(i+1))-1))){
  const h=A[i]&A[j]; if(p(h)>(i<3&&j<3?4:3)||pos(h).some(u=>A[u]&h))return false;
 }
 for(let i=3;i<18;i++){
  const k=pos(A[i]).sort((x,y)=>p((A[y]|N[y])&A[i])-p((A[x]|N[x])&A[i]));
  const m=[];
  function match(j,used){
   if(j===k.length)return true;
   const x=k[j];for(let y=0;y<8;y++)if(!(used>>y&1)&&m.every((v,h)=>{
    const b=w[y]>>v&1;return b?!(N[x]>>k[h]&1):!(A[x]>>k[h]&1);
   })){m.push(y);if(match(j+1,used|1<<y))return true;m.pop();}
   return false;
  }
  if(!match(0,0))return false;
 }
 return true;
}
function* charts(i){
 const others=[0,1,2].filter(x=>x!==i),[j,k]=others;
 const gl=group(i,j),gr=group(i,k),GP=g=>g[0]<(i===0?0:i===1?6:12)?perms(g):[g];
 for(const row of T){
  const [a,b]=row.map((x,k)=>p(x)===4?k:-1).filter(k=>k>=0);
  for(const [u,v] of [[a,b],[b,a]]){
   const l=pos(row[u]&~(1<<v),10),r=pos(row[v]&~(1<<u),10),s=Array.from({length:10},(_,i)=>i).filter(t=>t!==u&&t!==v&&!l.includes(t)&&!r.includes(t));
   assert.deepEqual([l.length,r.length,s.length],[3,3,2]);
   for(const pl of GP(gl))for(const pr of GP(gr)){
    const map=Array(10);map[u]=j;map[v]=k;
    [l,r,s].forEach((slots,q)=>slots.forEach((a,t)=>map[a]=[pl,pr,own(i)][q][t]));
    yield {row,map};
   }
  }
 }
}
const forms=[...Array(3)].map((_,i)=>[...charts(i)]);
assert.deepEqual(forms.map(x=>x.length),[10,60,360]);
const visits=[0,0,0], pass=[0,0,0], seeds=new Map();
function glue(i,A,N){
 if(i===3){seeds.set([...A,...N].join(','),[A,N]);return;}
 for(const {row,map} of forms[i]){
  visits[i]++;const a=A.slice(),n=N.slice();let ok=true;
  for(let x=0;x<10;x++)for(let y=x+1;y<10;y++)if(!set(a,n,map[x],map[y],row[x]>>y&1))ok=false;
  if(ok&&feasible(a,n)){pass[i]++;glue(i+1,a,n);}
 }
}
glue(0,B,N);
// When the two unaccounted Wagner slots at an ordinary H are adjacent,
// the adjacent exceptional slots are a chord and the accounted neighbors cross-match.
let checks=0;
for(let a=0;a<8;a++)for(const b of pos(w[a]))if(a<b){
 const x=w[a]&~(1<<b),y=w[b]&~(1<<a),u=255^((1<<a)|(1<<b)|x|y);
 const t=pos(u);assert.equal(t.length,2);
 if(w[t[0]]>>t[1]&1){
  checks++;
  assert(pos(x).every(i=>p(w[i]&y)===1));
  assert(pos(y).every(i=>p(w[i]&x)===1));
 }
}
assert.equal(checks,4);
let matching=0;
for(const [A] of seeds.values()){
 let pass=true;
 for(let v=3;v<12;v++){
  const [i,j]=pos(A[v]&7),a=A[v]&A[i]&~7,b=A[v]&A[j]&~7;
  if(p(a)!==2||p(b)!==2||!pos(a).every(u=>p(A[u]&b)===1)||!pos(b).every(u=>p(A[u]&a)===1)){pass=false;break;}
 }
 if(pass)matching++;
}
assert.equal(matching,0);
console.log(JSON.stringify({visits,pass,unique:seeds.size,matching}));
