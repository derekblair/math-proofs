'use strict';
// Exact four-complementary-cycle suppression/grafting replay. Edge identities retained.
function check(x,msg){if(!x)throw Error(msg??'assert');}
const cyclic=(vs,i)=>vs[(i+vs.length)%vs.length];
function run(colors,k,S,owner,twoTriangles=false){
 const n=colors.length,N=n+k,R=[],H=[],F=[],h0=[],h1=[];
 const add=(a,b,ar)=>{ar.push([a,b]);return ar.length-1;};
 for(let i=0;i<n;++i){
  const j=(i+1)%n;
  add(i,j,R);
  if(i<k){h0[i]=add(i,n+i,H);h1[i]=add(n+i,j,H);}
  else h0[i]=add(i,j,H);
 }
 for(const c of new Set(colors)){
  const V=colors.map((x,i)=>x===c?i:-1).filter(i=>i>=0);
  check(V.length===3);
  for(let i=0;i<V.length;++i){
   add(V[i],cyclic(V,i+1),R);
   add(V[i],cyclic(V,i+1),F);
  }
 }
 for(let i=0;i<k;++i)add(n+i,n+(twoTriangles ? 3*Math.floor(i/3)+(i+1)%3 : (i+1)%k),F);
 const OG=H.concat(F),red=String(H.map((_,i)=>i)),key=(a,b)=>[a,b].sort((u,v)=>u-v).join();
 check(new Set(OG.map(([a,b])=>key(a,b))).size===OG.length,'original simple');
 const adjacency=Array.from({length:n},()=>[]);
 for(const [e,[a,b]] of R.entries()){adjacency[a].push([b,e]);adjacency[b].push([a,e]);}
 check(adjacency.every(l=>l.length===4));
 function fedge(a,b){const j=F.findIndex(([v,w])=>key(v,w)===key(a,b));check(j>=0);return H.length+j;}
 let alt=0,om=0,allPresent=0; const profiles=new Set();
 function accept(ids){
  if(!S.every(i=>ids.includes(i)))return;
  if(ids.every(i=>i<n))return;
  ++alt;
  const lift=new Set();
  for(const e of ids){
    if(e>=n)lift.add(H.length+e-n);
    else {lift.add(h0[e]);if(e<k)lift.add(h1[e]);}
  }
  let mask=0;
  for(let i=0;i<k;++i)if(!ids.includes(i)){
    mask|=1<<i;
    check(owner[i]!==undefined);
    const s=owner[i];
    check(S.includes(s)&&Math.abs(s-i)===1);
    const old=s===i+1?h0[s]:h1[s], neu=s===i+1?h1[i]:h0[i];
    check(lift.delete(old));lift.add(neu);lift.add(fedge(n+s,n+i));
  }
  profiles.add(mask);if(mask)++om;else ++allPresent;
  check(lift.size===N && String([...lift].sort((a,b)=>a-b))!==red);
  const A=Array.from({length:N},()=>[]);
  for(const e of lift){const [a,b]=OG[e];A[a].push(b);A[b].push(a);}
  check(A.every(l=>l.length===2));
  const seen=new Set([0]),Q=[0];
  while(Q.length){for(const w of A[Q.pop()])if(!seen.has(w)){seen.add(w);Q.push(w);}}
  check(seen.size===N,'lift connectivity');
 }
 function go(v,used,es){
  if(es.length===n-1){for(const [w,e] of adjacency[v])if(w===0&&e>es[0])accept([...es,e]);return;}
  for(const [w,e] of adjacency[v])if(!(used&(1<<w)))go(w,used|(1<<w),[...es,e]);
 }
 go(0,1,[]);check(alt>0&&om>0);
 if(k===6)check(profiles.has(45),'four simultaneous insertions');
 const reducedParallel=R.length-new Set(R.map(([a,b])=>key(a,b))).size;
 return {vertices:N,removed:k,reducedParallel,complementaryComponents:twoTriangles?5:4,checkedAlternates:alt,expandedWithGraft:om,expandedWithoutGraft:allPresent,omissionProfiles:[...profiles].sort((a,b)=>a-b)};
}
console.log(JSON.stringify([
 run([0,1,2,0,1,2,0,1,2],3,[1],{0:1,2:1}),
 run([2,0,1,0,1,2,0,2,1],6,[1,4],{0:1,2:1,3:4,5:4}),
 run([0,0,1,2,1,2,0,1,2],3,[1],{0:1,2:1}),
 run([2,0,1,0,1,2,0,2,1],6,[1,4],{0:1,2:1,3:4,5:4},true)
]));
