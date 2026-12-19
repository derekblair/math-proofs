// Exact signed-overlap replay for order 62, support 28, degree excess 2.
// The small correspondence search is adapted from the earlier support-29 proof.
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);
function masks(n,k){const out=[];for(let i=0;i<1<<n;i++)if(pop(i)===k)out.push(i);return out;}
const types=(file,delta)=>JSON.parse(fs.readFileSync(file,'utf8')).types
 .filter(t=>t.maxThreshold==='inf'||t.maxThreshold>delta).map(t=>t.adj);
const ordinary=types(process.argv[2],2);
const nine=types(process.argv[3],0);
assert.equal(ordinary.length,7);assert.equal(nine.length,53);
console.log('ordinary and exceptional chart counts',ordinary.length,nine.length);
const near=new Map();
for(const T of ordinary){
 const d=T.map(pop),lo=pos(d.reduce((m,x,i)=>m|(x===2?1<<i:0),0)),hi=pos(d.reduce((m,x,i)=>m|(x===4?1<<i:0),0));
 assert(lo.length%2===0);
 assert(hi.length===0||hi.length===2);
 if(hi.length){
  const [x,y]=hi;assert(!(T[x]>>y&1));assert.equal(pop(T[x]|T[y]),6);
  const mid=pos(T[x]&T[y]);assert.equal(mid.length,2);assert(mid.every(i=>d[i]===2));
  const X=pos(T[x]&~T[y]),Y=pos(T[y]&~T[x]);
  assert(X.every(i=>Y.some(j=>T[i]>>j&1)));assert(Y.every(i=>X.some(j=>T[i]>>j&1)));
  if(lo.length===4)assert(lo.every(i=>lo.every(j=>!(T[i]>>j&1))));
 }else if(lo.length===2){
  assert.equal(T[lo[0]]&T[lo[1]],0);assert(!(T[lo[0]]>>lo[1]&1));
 }
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)if(T[i]===T[j]){
  if(d[i]===2)assert(pos(T[i]).every(k=>d[k]===4));
  if(d[i]===3)assert(pos(T[i]).some(k=>d[k]===4));
 }
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(i!==j&&!(T[i]>>j&1)){
  const k=[d[i],d[j],pop(T[i]&T[j])].join(',');
  if(!near.has(k))near.set(k,[]);
  near.get(k).push([T,i,j]);
 }
}
function allowedAt(A,B,phi,u,v,P){
 const jx=A[u],jy=B[v], d1=pop(jx), d2=pop(jy);
 const inv=Array(9).fill(-1);
 for(let i=0;i<9;i++)if(phi[i]>=0)inv[phi[i]]=i;
 const X=pos(jx),Y=pos(jy).map(z=>inv[z]>=0?inv[z]:9+z), common=X.filter(z=>Y.includes(z));
 const V=X.concat(Y.filter(z=>!X.includes(z)));
 const ex=near.get([d1,d2,common.length].join(','));if(!ex)return false;
 const at=(z,k)=>k===0?(z<9?z:-1):(z>=9?z-9:phi[z]);
 const known=(z,t)=>X.includes(z)&&X.includes(t)?A[at(z,0)]>>at(t,0)&1:
                       Y.includes(z)&&Y.includes(t)?B[at(z,1)]>>at(t,1)&1:null;
 const islow=(z)=>(z<9&&(P>>z&1))||((P>>u&1)&&common.includes(z));
 for(const [T,e,f] of ex){
  const m=Array(V.length).fill(-1),d=T.map(pop);
  const allowed=V.map(z=>pos((X.includes(z)?T[e]&~(1<<f):255^T[e])&(Y.includes(z)?T[f]&~(1<<e):255^T[f])&~((1<<e)|(1<<f))).filter(i=>!islow(z)||d[i]===2));
  const order=V.map((_,i)=>i).sort((a,b)=>allowed[a].length-allowed[b].length);
  function rec(q,used){
   if(q===V.length)return true;
   const vi=order[q];
   for(const i of allowed[vi])if(!(used>>i&1)){
    let ok=true;for(let k=0;k<q;k++){const vj=order[k], a=known(V[vi],V[vj]); if(a!==null&&(T[i]>>m[vj]&1)!==a){ok=false;break;}}
    if(ok){m[vi]=i;if(rec(q+1,used|(1<<i)))return true;}
   }
   return false;
  }
  if(rec(0,0))return true;
 }
 return false;
}
const hist=new Map(), examples={};let leaves=0,passes=0;
for(let a=0;a<nine.length;a++)for(let b=a;b<nine.length;b++){
 const A=nine[a],B=nine[b],d1=A.map(pop),d2=B.map(pop);
 const high1=d1.reduce((m,x,i)=>m|(x===4?1<<i:0),0),high2=d2.reduce((m,x,i)=>m|(x===4?1<<i:0),0);
 const h1=pop(high1),h2=pop(high2);
 if(h1<3||h2<3||(h1+h2)%2)continue;
 const H1=pos(high1).reduce((s,i)=>s+pop(A[i]&high1),0)/2;
 const H2=pos(high2).reduce((s,i)=>s+pop(B[i]&high2),0)/2;
 const l1=d1.filter(x=>x===2).length,l2=d2.filter(x=>x===2).length;
 if((l1+l2)%2)continue;
 for(const p of [3,4]){
  if(p>Math.min(h1,h2))continue;
  const q=h1+h2-2*p;
  for(let c=p;c<=7;c++)for(const C1 of masks(9,c)) {
   if(pop(C1&high1)<p)continue;
   const C=pos(C1), uD=A.map(x=>pop(x&C1));
   for(const C2 of masks(9,c)){
    if(pop(C2&high2)<p)continue;
    const Z=pos(C2),vD=B.map(x=>pop(x&C2));
    if(C.map(i=>uD[i]).sort().join("")!==Z.map(i=>vD[i]).sort().join(""))continue;
    const cand=C.map(i=>Z.filter(j=>uD[i]===vD[j]&&near.has([d1[i],d2[j],uD[i]].join(','))&&(!(d1[i]===4&&d2[j]===4)||uD[i]===2)));
    const ix=C.map((_,i)=>i);
    if(process.env.RARE_FIRST)ix.sort((a,b)=>cand[a].length-cand[b].length);
    const phi=Array(9).fill(-1);
    function match(s,used,P){
     if(pop(P)>p||pop(P)+C.length-s<p)return;
     if(s===C.length){
      leaves++;
      const D=pos(P).reduce((s,i)=>s+pop(A[i]&P),0)/2;
      if(D<q/2||c<3*p-2*D||D>H1||D>H2)return;
      if(C.some(x=>!(P>>x&1)&&pop(A[x]&P)>1))return;
      if(C.some(x=>!allowedAt(A,B,phi,x,phi[x],P)))return;
      for(let r=0;r<=D-q/2;r++){
       if(q===0&&r>0&&r<3)continue;
       const H=2*p+3*q/2+r;
       for(let L=H;L>=2*(p+q+r)-D;L-=3)if(2*L>=2*(p+q+r)+l1+l2){
        passes++;
        const key=[p,q,r,D,c,H,L].join(',');hist.set(key,(hist.get(key)||0)+1);
        if(!examples[key])examples[key]=[A,B,[...phi],P];
       }
      }
      return;
     }
     const at=ix[s],u=C[at];
     for(const v of cand[at])if(!(used>>v&1)){
      let ok=true; for(let k=0;k<s;k++){const z=C[ix[k]];if(((A[u]>>z)&1)!==((B[v]>>phi[z])&1)){ok=false;break;}}
      if(ok){phi[u]=v;match(s+1,used|1<<v,P|(d1[u]===4&&d2[v]===4?1<<u:0));phi[u]=-1;}
     }
    }
    match(0,0,0);
   }
  }
 }
}


assert.equal(leaves,3178);assert.equal(passes,40);
assert.deepEqual([...hist.entries()],[
 ["4,2,0,4,4,11,11",8],["4,2,0,4,4,11,8",8],["4,2,1,4,4,12,12",8],
 ["4,2,2,4,4,13,13",8],["4,2,3,4,4,14,14",8]
]);
const template=nine.filter(A=>A.filter(x=>pop(x)===4).length===5);
assert.equal(template.length,1);
assert(nine.every(A=>A.filter(x=>pop(x)===4).length<=5));
const V=template[0],d=V.map(pop),hi=pos(d.reduce((m,x,i)=>m|(x===4?1<<i:0),0));
const lone=hi.filter(i=>hi.every(j=>!(V[i]>>j&1)));
assert.equal(lone.length,1); const u=lone[0],P=hi.filter(x=>x!==u);
assert(P.every(i=>P.filter(j=>V[i]>>j&1).length===2));
const mid=pos(511).filter(i=>!hi.includes(i));
const groups=new Map();
for(const m of mid) {
 assert.equal(d[m],3);assert(V[m]>>u&1);
 const pair=P.filter(i=>V[m]>>i&1);
 assert.equal(pair.length,2);assert(!(V[pair[0]]>>pair[1]&1));
 groups.set(pair.join(','),(groups.get(pair.join(','))||0)+1);
}
assert.deepEqual([...groups.values()],[2,2]);
for(const [a,b,phi,pp] of Object.values(examples)){
 if(JSON.stringify(a)!==JSON.stringify(V)||JSON.stringify(b)!==JSON.stringify(V))console.log('NEW',a,b);
 assert.equal(pp,P.reduce((m,x)=>m|(1<<x),0));
 assert(phi.every((x,i)=>(x>=0)===P.includes(i)));
}
console.log('exact overlap leaves',leaves,'necessary placements',passes);
for(const [k,n] of hist)console.log(k,n);
console.log('sole exceptional template',V.join(','));
console.log('PASS support28 A2 overlap and final local twin inputs');
