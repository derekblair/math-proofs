import assert from "node:assert/strict";
const p=65537,mod=x=>((x%p)+p)%p;
function inv(x){assert.notEqual(x,0);let r=1,e=p-2;while(e){if(e&1)r=mod(r*x);x=mod(x*x);e>>=1;}return r;}
let seed=744545;
function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;}
function* words(n,k){if(!k){yield [];return;}for(const t of words(n,k-1))for(let a=0;a<n;a++)yield [a,...t];}
const range=n=>Array.from({length:n},(_,i)=>i);
function comb(a,k){return k?a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(t=>[x,...t])):[[]];}
let cells=0,matrixCases=0;
for(const [h,s,n] of [[2,1,3],[3,1,2],[3,2,2],[3,2,3],[4,3,2]]){
 const all=comb(range(h+s),h), H=range(h).map(x=>x+s);
 const q=[...words(n,h)],d=q.length;
 const id=w=>w.reduce((a,b)=>a*n+b,0);
 const selectors=all.filter(S=>range(s).every(x=>S.includes(x)));
 const outside=all.filter(S=>!S.every(x=>H.includes(x)));
 const eta=outside.map(()=>range(d).map(rand));
 const u=Array.from({length:s},()=>rand()%n);
 for(const t of [0,1,3,137]){
  const matrix=q.map(y=>{
   const r=Array(d).fill(0),uy=[...u,...y];
   for(const v of words(n,s+h)){
    let c=1;
    outside.forEach((S,i)=>{
     const nominal=!selectors.includes(S)||S.every(j=>v[j]===uy[j])?1:0;
     c=mod(c*mod(nominal+t*eta[i][id(S.map(j=>v[j]))]));
    });
    const i=id(v.slice(s));r[i]=mod(r[i]+c);
   }
   return r;
  });
  if(t===0)matrix.forEach((r,i)=>r.forEach((x,j)=>assert.equal(x,+(id(q[i])===j))));
  else{
   // Perturbed selector evaluation still gives exactly this linear data map.
   const D=range(d).map(rand);
   q.forEach((y,i)=>{
    const uy=[...u,...y];let exact=0;
    for(const v of words(n,s+h)){
     let product=D[id(v.slice(s))];
     outside.forEach((S,j)=>{
      const nominal=!selectors.includes(S)||S.every(k=>v[k]===uy[k])?1:0;
      product=mod(product*mod(nominal+t*eta[j][id(S.map(k=>v[k]))]));
     });
     exact=mod(exact+product);
    }
    assert.equal(exact,matrix[i].reduce((a,z,j)=>mod(a+z*D[j]),0));
   });
  }
  matrixCases++;
  cells+=d*d;
 }
}
const mob=(M,N)=>[
 mod(M[0]*N[0]+M[1]*N[2]),mod(M[0]*N[1]+M[1]*N[3]),
 mod(M[2]*N[0]+M[3]*N[2]),mod(M[2]*N[1]+M[3]*N[3])
];
let unary=0;
for(let trial=0;trial<1000;trial++){
 let x=rand(),y=x,M=[1,0,0,1];
 for(let step=0;step<12;step++){
  const k=step%5,c=rand();
  const E=k===0?[1,c,0,1]:k===1?[mod(-1),c,0,1]:k===2?[c,0,0,1]:k===3?[0,c,1,0]:[1,0,0,c];
  const div=mod(E[2]*y+E[3]);if(!div)continue;
  y=mod(mod(E[0]*y+E[1])*inv(div));
  M=mob(E,M);
  const d=mod(M[2]*x+M[3]);assert.notEqual(d,0);
  assert.equal(y,mod(mod(M[0]*x+M[1])*inv(d)));
  unary++;
 }
}
console.log({matrixCases,cells,unary});
