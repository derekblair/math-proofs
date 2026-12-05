"use strict";

const V=Array.from({length:9},(_,i)=>i);
const E=V.flatMap(a=>V.filter(b=>b>a&&Math.floor(a/3)!==Math.floor(b/3)).map(b=>[a,b]));
const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const labelPairs=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]], colors=[0,1,2,3];
function packets(mask){
 const ids=E.map((_,i)=>i).filter(i=>mask>>i&1);
 const em=E.map(([a,b])=>(1<<a)|(1<<b));
 const s=new Map();
 function rec(H,X){
  const j=X.length;
  if(j===9){
   const norm=R=>R.map(a=>a.sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]);
   const rows=norm([X.slice(0,3),X.slice(3,6),X.slice(6)]);
   const cols=norm(perm[0].map(c=>[X[c],X[c+3],X[c+6]]));
   s.set(JSON.stringify([rows,cols]),[rows,cols]);return;
  }
  for(const i of ids)if(!(H>>i&1)&&X.every((u,a)=>
   (Math.floor(a/3)!==Math.floor(j/3)&&a%3!==j%3)||!(em[u]&em[i])))
   rec(H|(1<<i),X.concat(i));
 }
 rec(0,[]);return [...s.values()];
}
function fixture(P){
 const state=[];
 function visit(i,R){
  if(i===3){
   state.push(R.flatMap((packet,j)=>packet.map((arr,k)=>{
     const side=labelPairs[j][k], [p,q]=colors.filter(w=>!side.includes(w));
     return {p,q,L:arr.map(row=>V.filter(z=>!row.some(n=>E[n].includes(z))))};
   })).sort((a,b)=>a.p-b.p||a.q-b.q));
   return;
  }
  for(const packet of packets(P[i]))visit(i+1,R.concat([packet]));
 }
 visit(0,[]);return state;
}
const mod=x=>(x%3+3)%3;
function coeffMatrix(states,signs){
 // 18 local slopes, 18 intercepts, 6 Latin coefficients b, 3 constants c.
 const rows=Array.from({length:36},()=>[]), inequations=[];
 const varCount=45;
 for(const [i,{p,q,L}] of states.entries()){
  const a=p===0?1:(signs>>(i-3)&1?-1:1);
  for(const [t,Z] of L.entries()){
   if(Z.length!==3)throw Error("bad literal depth-two neighbourhood");
   inequations.push({linear:[[3*i+t,1]],rhs:0});
   for(const [k,z] of Z.entries()){
    const x=[[3*i+t,k],[18+3*i+t,1]];
    const y=x.map(([j,c])=>[j,a*c]);
    y.push([36+i,t]);if(p!==0)y.push([42+i-3,1]);
    rows[4*z+p].push(x);rows[4*z+q].push(y);
   }
  }
  inequations.push({linear:[[36+i,1]],rhs:0});
 }
 const dense = (S,rhs=0)=>{
  const r=new Int8Array(varCount+1);
  for(const [u,v] of S)r[u]=mod(r[u]+v);
  r[varCount]=mod(rhs);
  return r;
 };
 const R=rows.map(L=>{
  if(L.length!==3)throw Error("zero-colour has wrong slot degree");
  inequations.push({linear:L[0].concat(L[1].map(([a,b])=>[a,-b])),rhs:0});
  return dense(L.flat());
 });
 // The last global affine relabelling of singleton coordinates fixes both.
 R.push(dense([[36,1]],1),dense([[18,1]],0));
 return {R,I:inequations.map(o=>dense(o.linear,o.rhs)),varCount};
}
// Independent rank via incremental coefficient-row span; no augmented
// constants, no swaps, and no backward elimination.
function rankBySpan(rows,n){
 const basis = new Map();
 for(const row of rows){
  const v=Array.from(row.slice(0,n));
  for(let j=0;j<n;j++){
   if(!v[j])continue;
   if(!basis.has(j)){
    const a=v[j];for(let k=j;k<n;k++)v[k]=mod(a*v[k]);
    basis.set(j,v);break;
   }
   const old=basis.get(j),a=v[j];for(let k=j;k<n;k++)v[k]=mod(v[k]-a*old[k]);
  }
 }
 return basis.size;
}
function affineEnumeration({R,I,varCount:n},short=false){
 const pivot=[];
 for(let j=0;j<n;j++){
  const k=pivot.length,t=R.findIndex((r,i)=>i>=k&&r[j]!==0);
  if(t<0)continue;
  [R[t],R[k]]=[R[k],R[t]];
  const scale=R[k][j];
  for(let f=j;f<=n;f++)R[k][f]=mod(R[k][f]*scale);
  for(let i=0;i<R.length;i++)if(i!==k&&R[i][j]){
   const c=R[i][j];for(let f=j;f<=n;f++)R[i][f]=mod(R[i][f]-c*R[k][f]);
  }
  pivot.push(j);
 }
 if(R.slice(pivot.length).some(r=>r[n]))return {ways:0,rank:pivot.length,nodes:0};
 const free=Array.from({length:n},(_,i)=>i).filter(i=>!pivot.includes(i));
 for(const r of I)for(const [i,j] of pivot.entries()){
  if(!r[j])continue;
  const c=r[j];
  for(let f=j;f<=n;f++)r[f]=mod(r[f]-c*R[i][f]);
 }
 const tests=I.map(r=>({rhs:r[n],terms:free.filter(f=>r[f]).map(f=>[f,r[f]])}));
 if(tests.some(t=>!t.terms.length&&!t.rhs))return {ways:0,rank:pivot.length,nodes:0};
 // Prefer coordinates that can finish many tests early.
 const order=[],remaining=new Set(free);
 while(remaining.size){
  const s=[...remaining].sort((a,b)=>{
   const score=x=>tests.reduce((n,t)=>t.terms.some(([f])=>f===x)?
    n+1/Math.pow(3,t.terms.filter(([f])=>remaining.has(f)).length):n,0);
   return score(b)-score(a);
  })[0];
  order.push(s);remaining.delete(s);
 }
 const bucket=order.map((_,j)=>tests.filter(t=>t.terms.length&&Math.max(...t.terms.map(([f])=>order.indexOf(f)))===j));
 let ways=0,nodes=0;
 const val=new Int8Array(n);
 function visit(i){
  nodes++;
  if(i===order.length){ways++;return short;}
  const t=order[i];
  for(let v=0;v<3;v++){
   val[t]=v;
   if(bucket[i].every(test=>mod(test.terms.reduce((s,[f,c])=>s+val[f]*c,0)-test.rhs)!==0)&&visit(i+1))return true;
  }
  return false;
 }
 visit(0);
 return {ways,rank:pivot.length,nodes,free:free.length};
}

const square=[];
for(const a of perm)for(const b of perm)for(const c of perm){
 const M=[a,b,c];if([0,1,2].every(j=>new Set(M.map(r=>r[j])).size===3))square.push(M);
}
function literalCount(state) {
 const option=[];
 for(const [i,{p,q,L}] of state.entries()){
  const out=[];
  for(const M of square){
   if(p===0&&(M[0][0]!==0||M[0][1]!==1))continue;
   if(i===0&&M[1][0]!==1)continue;
   for(const a of perm)for(const b of perm)for(const c of perm){
    if(i===0&&a[0]!==0)continue;
    let tag=0n,legal=true;
    for(const [t,row] of [a,b,c].entries())for(const [k,x] of row.entries()){
     const z=L[t][k],y=M[t][x];
     const u=(1n<<BigInt(12*z+3*p+x))|(1n<<BigInt(12*z+3*q+y));
     if(u&tag)legal=false;
     tag|=u;
    }
    if(legal)out.push({tag, sign:p!==0 && mod(M[0][1]-M[0][0])===2 ? 1<<(i-3) : 0});
   }
  }
  option.push(out);
 }
 const ways=new Array(8).fill(0);
 function cover(groups,used,sign){
  if(!groups.length){ways[sign]++;return;}
  let at=0,best=Infinity,cand;
  for(const [i,g] of groups.entries()){
   const a=g.filter(m=>!(m.tag&used));
   if(!a.length)return;
   if(a.length<best){at=i;best=a.length;cand=a;}
  }
  const rest=groups.filter((_,i)=>i!==at);
  for(const m of cand)cover(rest,used|m.tag,sign|m.sign);
 }
 cover(option,0n,0);
 return ways;
}

const symmetric=[29131,117178372,17010224];
const samples=[[[29131,691764,133496832],16384],[[45938,42140813,92030976],0],[[276122,16976229,116965376],256],[[287635,3343468,130586624],2],[[288440,3342663,130586624],0],[[304339,42599212,91314176],0],[[320402,10030093,123867232],0],[[337253,101745306,32135168],0],[[792220,21129251,112296256],0],[[796444,21121187,112300096],0],[[799656,83987463,49430608],0],[[811700,84051019,49355008],0],[[815778,102796301,30605648],0],[[828308,43123787,90265632],0],[[829556,21168523,112219648],0],[[830256,42075335,91312136],0],[[895080,17974407,115348240],0],[[1843996,21055587,111318144],0],[[2627000,18031111,113559616],0],[[2634600,26264595,105318532],0],[[2638712,43033607,88545408],0],[[2643100,4622627,126952000],0],[[2644146,13697805,117875776],0],[[2659621,101001290,30556816],0],[[2672805,51839050,79705872],0],[[2892972,58886211,72438544],0],[[2902188,109122067,22193472],0],[[3679532,29411409,101126786],0]];
function validate(P){
 if(P.some((m,i)=>E.filter((_,e)=>m>>e&1).length!==9||
                  P.some((n,j)=>i!==j&&(m&n))||
                  [0,1,2].some(g=>E.every(([a,b],e)=>!(m>>e&1)||
                           (Math.floor(a/3)!==g&&Math.floor(b/3)!==g)))))
  throw Error("invalid starting packets");
}
function check(S,expected){
 const A=Array.from({length:8},(_,i)=>{
  const M=coeffMatrix(S,i), r=rankBySpan(M.R,M.varCount), a=affineEnumeration(M);
  if(r!==a.rank) throw Error("disagreement in independent coefficient rank");
  return a;
 });
 const literal=literalCount(S);
 if(A.reduce((s,a)=>s+a.ways,0)!==expected||A.some((a,i)=>a.ways!==literal[i]))
  throw Error("mismatching literal or linear count");
 return A;
}
validate(symmetric);
const controls=fixture(symmetric);
if(controls.length!==8)throw Error("bad symmetric census");
for(const S of controls)if(check(S,16384).some(o=>o.ways!==2048||o.rank!==22))
 throw Error("unexpected symmetric rank or sign counts");
const actual=[];
for(const [P,count] of samples){validate(P);const r=check(fixture(P)[0],count).map(o=>o.ways);if(count)actual.push(r);}
console.log({symmetric:8,signPatterns:8,normalPerSymmetricChart:16384,samples:samples.length,
 samplePositive:actual, quotientFactor:6**4, rawPerSymmetricChart:16384*6**4});

