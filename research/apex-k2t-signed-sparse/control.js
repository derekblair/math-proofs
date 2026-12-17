"use strict";
const assert=require("node:assert/strict");
const V=n=>Array.from({length:n},(_,i)=>i);
let seed=39053;function R(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/64)%n;}
const st={fixtures:0,leftPins:0,pinNonzero:0,lowRight:0,highRight:0,tagTuples:0,liveZeros:0,injectiveChecks:0,lowLowTags:0,lowLowNonzero:0};
for(const n of [3,4,5])for(const t of (n===3?[2,3,4,5,6,7,8,9]:[2,3,4]))for(let test=0;test<16;test++){
 const labels=V(n), roles=V(3+t), E=Array.from({length:n},()=>Array(n).fill(false));
 for(const a of labels)for(const b of labels)if(a<b)E[a][b]=E[b][a]=test%3===0||R(5)>0;
 const degree=labels.map(a=>E[a].filter(Boolean).length), L=test%n, L2=Math.floor(test/2)%n, T=(test*5+Math.floor(test/n))%(3*n);
 const internal=[[0,1],[1,2]];
 const edges=internal.concat(V(3).flatMap(i=>V(t).map(j=>[i,3+j])));
 const W=new Map(edges.map(([i,j])=>[100*i+j,labels.map(()=>labels.map(()=>R(5)-2))]));
 const U=roles.map(()=>labels.map(()=>R(5)-2));
 const domains=roles.map(r=>(test+r)%4===0?labels.filter(a=>a!==(test+2*r)%n):labels);
 const ok=(i,j,a,b)=>E[a][b];
 function val(i,j,a,b){if(i>j)return val(j,i,b,a);if(!W.has(100*i+j))return 1;return ok(i,j,a,b)?W.get(100*i+j)[a][b]:0;}
 const tag=(i,x)=>Number(domains[i].includes(x))*U[i][x];
 function direct(inj){
  const tuple=[];let ret=0;
  function walk(i){
   if(i===roles.length){
    let v=tuple.reduce((p,a,j)=>p*tag(j,a),1)*edges.reduce((p,[a,b])=>p*val(a,b,tuple[a],tuple[b]),1);
    if(!v)st.liveZeros++;ret+=v;return;
   }
   for(const a of domains[i])if((!inj||!tuple.includes(a))&&edges.filter(([j,k])=>k===i).every(([j,k])=>E[tuple[j]][a])){tuple.push(a);walk(i+1);tuple.pop();}
  }
  walk(0);return ret+0;
 }
 let low=0,high=0;
 for(const p of [0,1,2])for(const v of domains[p])if(degree[v]<=(p===1?L:L2)){
  const [i,j]=V(3).filter(r=>r!==p);
  const D=r=>domains[r].filter(a=>(p===1||degree[a]>(r===1?L:L2))&&(!W.has(100*Math.min(p,r)+Math.max(p,r))||E[a][v]));
  for(const a of D(i))for(const b of D(j)){
   let s=tag(p,v)*tag(i,a)*tag(j,b)*val(p,i,v,a)*val(p,j,v,b)*val(i,j,a,b);
   for(const x of V(t).map(h=>h+3))s*=domains[x].filter(z=>E[z][v]).reduce((acc,z)=>acc+tag(x,z)*val(p,x,v,z)*val(i,x,a,z)*val(j,x,b,z),0);
   low+=s;st.leftPins++;if(s)st.pinNonzero++;
  }
 }
 const folds=[0,2].map(i=>{
  const M=new Map();
  for(const a of domains[i])if(degree[a]<=L2){
   const tslots=[1,...V(t).map(s=>3+s)],cand=tslots.map(j=>domains[j].filter(x=>E[a][x]&&(j!==1||degree[x]>L)));
   let tags=[];
   function push(k,s){
    if(k===cand.length){const key=tags.join(","); M.set(key,(M.get(key)||0)+s);st.lowLowTags++;return;}
    for(const b of cand[k]){tags.push(b);push(k+1,s*val(i,tslots[k],a,b));tags.pop();}
   }
   push(0,tag(i,a));
  }return M;
 });
 for(const [key,a] of folds[0])if(folds[1].has(key)){
  const xs=key.split(",").map(Number),v=a*folds[1].get(key)*tag(1,xs[0])*xs.slice(1).reduce((p,b,j)=>p*tag(3+j,b)*val(1,3+j,xs[0],b),1);
  low+=v;if(v)st.lowLowNonzero++;
 }
 const H=V(3).map(i=>domains[i].filter(a=>degree[a]>(i===1?L:L2)));
 const moments=V(t).map(r=>{
  r+=3; const M=new Map(), hi=[];
  const key=(a,b,c)=>(a*n+b)*n+c;
  for(const x of domains[r]){
   const N=H.map(H=>H.filter(y=>E[x][y])), dx=N.reduce((p,es)=>p+es.length,0);
   if(dx<=T){
    if(N.every(es=>es.length))st.lowRight++;
    for(const a of N[0])for(const b of N[1])for(const c of N[2]){
     const k=key(a,b,c);M.set(k,(M.get(k)||0)+tag(r,x)*val(0,r,a,x)*val(1,r,b,x)*val(2,r,c,x));
    }
   }else{hi.push(x);if(N.every(es=>es.length))st.highRight++;}
  }
  return (a,b,c)=>{
   const pairEntries=hi.map(x=>val(0,r,a,x)*val(1,r,b,x)*tag(r,x));
   return (M.get(key(a,b,c))||0)+hi.reduce((acc,x,i)=>acc+pairEntries[i]*val(2,r,c,x),0);
  };
 });
 for(const a of H[0])for(const b of H[1])for(const c of H[2]){
  const im=[a,b,c];
  high+=moments.reduce((p,f)=>p*f(a,b,c),1)*im.reduce((p,x,i)=>p*tag(i,x),1)*internal.reduce((p,[i,j])=>p*val(i,j,im[i],im[j]),1);
  st.tagTuples++;
 }
 assert.equal(low+high+0,direct(false));
 if(test%4===0&&t<=4){
  function partitions(xs){if(!xs.length)return [[]];let [x,...Y]=xs;return partitions(Y).flatMap(P=>[[[x],...P],...P.map((C,i)=>P.map((D,j)=>i===j?[x,...D]:D))]);}
  function mu(P){return P.reduce((p,X)=>p*((X.length-1)%2?-1:1)*V(X.length-1).reduce((s,i)=>s*(i+1),1),1);}
  let inj=0;
  for(const L of partitions([0,1,2]))for(const R of partitions(V(t).map(j=>3+j))){
   const P=[...L,...R], ord=new Map(P.flatMap((X,i)=>X.map(x=>[x,i])));
   if(edges.some(([a,b])=>ord.get(a)===ord.get(b)))continue;
   let value=0, im=[];
   function run(i){
    if(i===P.length){
     value+=roles.reduce((p,r)=>p*tag(r,im[ord.get(r)]),1)*edges.reduce((p,[a,b])=>p*val(a,b,im[ord.get(a)],im[ord.get(b)]),1);return;
    }
    for(const a of labels){im.push(a);run(i+1);im.pop();}
   }
   run(0);inj+=mu(P)*value;
  }
  assert.equal(inj+0,direct(true));st.injectiveChecks++;
 }
 st.fixtures++;
}
assert(Object.values(st).every(x=>x>0));console.log(JSON.stringify(st));
const S=10000n, cert=[[3,2760,6625,4140,18290],[4,2190,7040,4380,18810],[5,1830,7310,4540,19160],[6,1560,7530,4680,19420],[7,1370,7680,4800,19620],[8,1220,7812,4830,19770],[9,1096,7916,4940,19910]];
for(const arr of cert){
 const [k,s,L,T,F]=arr.map(BigInt), h=S-s, b=S-L;
 assert(4n*S+5n*L<=4n*F);
 assert(S+k*s<=F);
 assert(4n*h*(F-S-h)>=s*s);
 assert(S+2n*T<=F);
 const [x,y,z]=[h+b,h,S-T].sort((a,b)=>a>b?-1:a<b?1:0),p=x*y,q=z*(x+y);
 assert(p>=q?x+y<=F:(p+q)**2n<=4n*x*y*z*F);
 assert(F<2n*S);
}
console.log("exact apex(K2,t) signed branch budgets PASS (t=3..9)");
