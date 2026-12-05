'use strict';
const fs=require('node:fs'), assert=require('node:assert/strict');
const ijs=[[0,1],[0,2],[1,2]];
const ht=new Map([[3,[1]],[4,[0,2]],[5,[3]],[6,[0]],[10,[0]]]);
const raw=['empty','1:0','1:0,1:0','1:0,1:0,1:0','1:0,1:0,1:0,1:0','1:0,1:0,2:1','1:0,1:0,3:2','1:0,1:0,4:4','1:0,2:1','1:0,3:2','1:0,4:3','1:0,4:4','2:1','2:1,2:1','3:2','4:3','4:4','5:5'];
const ps=raw.map(w=>[w,...(w==='empty'?[0,0]:w.split(',').reduce(([n,d],p)=>{const [x,y]=p.split(':').map(Number);return[n+x,d+y]},[0,0]))]);
const v=Array.from({length:4},(_,i)=>i);
function type(G,S,d){
 return ijs.reduce((T,P,i)=>{for(const j of P)T[j]+=d(S[i],G[i]);return T;},[0,0,0]);
}
function pures(){
 const groups=new Map(v.map(i=>[i+'00',new Set()]));
 for(const X of ps)for(const Y of ps)for(const Z of ps){
  const g=[X,Y,Z],num=g.filter(x=>x[1]).length;
  if(num<2||num===2&&g.filter(x=>x[0]==='5:5').length===2)continue;
  for(const S of [[0,0,0],[1,0,0],[2,0,0],[3,0,0]]){
   if(S[0]&&X[1])continue;
   const e=type(g,S,(x,_)=>+(x===1));
   const H=type(g,S,(x,p)=>p[1]+ +(x===3));
   if(H.every(x=>x===10)||H.some(x=>!ht.has(x)))continue;
   const low=H.reduce((n,x,i)=>n+Math.min(...ht.get(x).filter(y=>y>=e[i]).map(y=>y-e[i])),0);
   const P=g.reduce((n,x)=>n+x[1],0),d=g.reduce((n,x)=>n+x[2],0);
   for(let s=d+ +(S[0]===3)- +(S[0]===1);s>=4;s-=3){
    if(s<=P-d||s<low)continue;
    if(num===2&&H[g.findIndex(x=>x[1]===0)===0?2:g.findIndex(x=>x[1]===0)===1?1:0]===10&&s<2*(P-d))continue;
    groups.get(S.join('')).add(g.map((w,j)=>w[0]+'@'+S[j]).sort().join('|')+';'+s);
   }
  }
 }
 return new Map([...groups].map(([x,y])=>[x,y.size]));
}
function noReciprocals(){
 const res=new Map();
 for(const a of v)for(const b of v)for(const c of v)if(a<=b&&b<=c){
  const S=[a,b,c], E=S.filter(x=>x===3).length-S.filter(x=>x===1).length;
  let count=0;
  if(E>=1)for(let x=0;x<=4;x++)for(let y=0;y<=4;y++)for(let z=0;z<=4;z++){
   const G=[x,y,z];if(S.some((u,j)=>u&&G[j]))continue;
   const q0=type(G,S,(u,p)=>+(u===3)+p),out=new Set();
   for(let q=2;q/2<=E;q+=2){
    const p=q/2,K=E-p,slots=Array(p).fill(0),L=Array(q).fill(0);
    function alc(i,rem,f){
     if(i===p){f();return;}
     for(let t=0;t<=rem;t++){slots[i]=t;alc(i+1,rem-t,f);}
    }
    function labels(i,H){
     if(i===q){if(H.every(x=>ht.has(x)))alc(0,K,()=>{
      const d=slots.map((s,j)=>[s,...L.slice(2*j,2*j+2).sort()].join(',')).sort();
      out.add(d.join('|'));
     });return;}
     for(let t=0;t<3;t++){L[i]=t;H[t]++;labels(i+1,H);H[t]--;}
    }
    labels(0,q0.slice());
   }
   count+=out.size;
  }
  res.set(S.join(''),count);
 }
 return res;
}
function audit(path,expect){
 const S=fs.readFileSync(path,'utf8'),rows=new Map();
 for(const x of S.split('\n')){
  const m=x.match(/statuses (\d+) packet mode ([01]) raw (\d+) .* unique (\d+) sha256 ([a-f0-9]{64})$/);
  if(m){const R=rows.get(m[1])||{};assert.equal(R['p'+m[2]],undefined);R['p'+m[2]]=m.slice(3);rows.set(m[1],R);continue;}
  const n=x.match(/statuses (\d+) completion mode ([01]) (\{.*\})$/);
  if(n){const R=rows.get(n[1]);assert(R);assert.equal(R['c'+n[2]],undefined);R['c'+n[2]]=JSON.parse(n[3]);}
 }
 assert.deepEqual([...rows.keys()].sort(),[...expect.keys()].sort());
 for(const [w,r] of rows){assert.deepEqual(r.p0,r.p1);assert.equal(+r.p0[0],expect.get(w),w);
   for(const d of [r.c0,r.c1]){assert(d);assert.equal(d.cap,0);assert.equal(d.whole,0);}
 }
 for(const i of [0,1])assert(S.includes('Fano flag positive signed typed-completion passes mode '+i));
}
const [p,q]=process.argv.slice(2);
const X=pures(),Y=noReciprocals();audit(p,X);audit(q,Y);
console.log('PASS independent normalized arithmetic coverage',JSON.stringify([...X]),JSON.stringify([...Y].filter(([_,n])=>n)));
