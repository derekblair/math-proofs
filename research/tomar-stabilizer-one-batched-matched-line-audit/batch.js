"use strict";

// The literal baseline and PG control follow the exact pinned PR #165
// research/tomar-binary-interior-gates/verify.js. The affine chart sampler
// follows research/tomar-pencil-eight-sign-audit in the same PR.
// The shared seven-exterior-row enumerator is tested against literal rows.
"use strict";

const P=[];
for(let i=1;i<81;i++){
 const q=Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3);
 if(q.find(a=>a)===1)P.push(q);
}
const key=q=>{const t=q.find(a=>a);return q.map(x=>x*t%3).join("");};
const pos=new Map(P.map((q,i)=>[key(q),i]));
const seen=new Map();
for(let a=0;a<40;a++)for(let b=a+1;b<40;b++){
 const u=P[a],v=P[b],sum=k=>pos.get(key(u.map((x,i)=>(x+k*v[i])%3)));
 const L=[a,b,sum(1),sum(2)].sort((x,y)=>x-y);seen.set(L.join(","),L);
}
const blocks=[...seen.values()];
const normalTypes=[
 [[0,1,0,0],[0,0,1,0],[0,0,0,1],[0,1,1,1]],
 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]],
];
const bits=(n)=>{let c=0;for(;n;n&=n-1)c++;return c;};
function perms(n) {
 const result=[];
 function rec(row,mask){
  if(row.length===n){result.push(row);return;}
  for(let i=0;i<n;i++)if(!(mask>>i&1))rec(row.concat(i),mask|1<<i);
 }
 rec([],0);return result;
}
const lat=[];
function latin(a) {
 const i=a.length;
 if(i===9){lat.push(a);return;}
 const row=Math.floor(i/3),col=i%3;
 for(let x=0;x<3;x++){
  if(a.slice(3*row).includes(x)||a.some((y,k)=>y===x&&k%3===col))continue;
  latin(a.concat(x));
 }
}
latin([]);
const oa3=lat.flatMap(a=>lat.filter(b=>new Set(a.map((x,i)=>3*x+b[i])).size===9).map(b=>[a,b]));
function setup(type) {
 const normals=normalTypes[type];
 const labels=P.map(x=>normals.reduce((m,n,i)=>m|
  (n.reduce((a,y,j)=>a+y*x[j],0)%3===0?1<<i:0),0));
 const point=m=>P.map((_,i)=>i).filter(i=>labels[i]===m);
 const exterior=blocks.filter(L=>L.reduce((a,x)=>a&labels[x],15)===0);
 const shared=blocks.filter(L=>bits(L.reduce((a,x)=>a&labels[x],15))===2);
 const interior=[0,1,2,3].map(p=>{
  const X=point(1<<p);
  const other=[0,1,2,3].filter(x=>x!==p);
  const rows=other.map(q=>point((1<<p)|(1<<q)));
  if(type===0){
   return oa3.map(([a,b])=>{
    const [I,J,K]=rows;
    return [[...X,...point(15)],...I.flatMap((i,x)=>J.map((j,y)=>[i,j,K[a[3*x+y]],X[b[3*x+y]]]))];
   });
  }
  const out=[];
  for(let z=0;z<2;z++)for(const S of perms(4)){
   const ys=S.map((u,i)=>{
    const j=i>>1,k=i&1;
    return [X[u],rows[0][j],rows[1][k],rows[2][j^k^z]];
   });
   for(const [i,q] of other.entries()){
    const h=point(15^(1<<q))[0];
    for(const x of rows[i])ys.push([x,h,...X.filter(w=>!ys.slice(0,4).some(row=>row.includes(w)&&row.includes(x)))]);
   }
   out.push(ys);
  }
  return out;
 });
 return {labels,exterior,shared,interior};
}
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
function affineEnumeration({R,I,varCount:n},short=false,onSolution=null){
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
  if(i===order.length){ways++;if(!onSolution)return short; const x=Int8Array.from(val);for(const [i,j] of pivot.entries())x[j]=mod(R[i][n]-free.reduce((s,k)=>s+R[i][k]*x[k],0));return onSolution(x);}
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

function chartSetup(masks,index,ordinal=0){
 const labels=Array(9).fill(0);
 for(let i=0;i<4;i++)labels.push(...Array(3).fill(1<<i));
 const groups=[];
 for(let p=0;p<4;p++)for(let q=p+1;q<4;q++){
  const label=15^(1<<p|1<<q);
  groups.push({p,q,label});
  labels.push(...Array(3).fill(label));
 }
 labels.push(15);
 const type=label=>groups.findIndex(x=>x.label===label);
 const points=m=>labels.flatMap((l,i)=>l===m?[i]:[]);
 const zeroLines=[0,1,2].map(g=>[39,3*g,3*g+1,3*g+2]);
 const list=masks.map(m=>packets(m));
 const a0=Math.floor(ordinal/(list[1].length*list[2].length));
 const a1=Math.floor(ordinal/list[2].length)%list[1].length;
 const a2=ordinal%list[2].length;
 const chosen=[list[0][a0],list[1][a1],list[2][a2]];
 const states=Array(6);
 for(const [i,[rows,cols]] of chosen.entries()){
  const [l0,l1]=labelPairs[i].map(([p,q])=>1<<p|1<<q);
  const [u,v]=[type(l0),type(l1)];
  const make=R=>R.map(row=>V.filter(z=>!row.some(n=>E[n].includes(z))));
  states[u]={...groups[u],L:make(rows)};
  states[v]={...groups[v],L:make(cols)};
  for(const [a,row] of rows.entries())for(const e of row){
   const b=cols.findIndex(c=>c.includes(e));
   zeroLines.push([...E[e],21+3*u+a,21+3*v+b]);
  }
 }

 if(index<0){
  for(const [i,{p,q,L}] of states.entries())for(const [t,Z] of L.entries())for(const z of Z)
   zeroLines.push([z,9+3*p,9+3*q,21+3*i+t]);
  return {labels,exterior:zeroLines,states};
 }
 let seen=0, sol=null, chosenSigns;
 for(let i=0;i<8&&!sol;i++){
  affineEnumeration(coeffMatrix(states,i),true,x=>{
   if(seen++!==index)return false;
   sol=x;chosenSigns=i;return true;
  });
 }
 if(!sol)throw Error('no requested exterior');
 for(const [i,{p,q,L}] of states.entries()){
  const a=p===0?1:chosenSigns>>(i-3)&1?-1:1;
  for(const [t,Z] of L.entries())for(const [k,z] of Z.entries()){
   const x=mod(sol[3*i+t]*k+sol[18+3*i+t]);
   const y=mod(a*x+sol[36+i]*t+(p===0?0:sol[42+i-3]));
   zeroLines.push([z,9+3*p+x,9+3*q+y,21+3*i+t]);
  }
 }
 const interior=[0,1,2,3].map(p=>{
  const X=points(1<<p);
  const [I,J,K]=[0,1,2,3].filter(q=>q!==p).map(q=>points(1<<p|1<<q));
  return oa3.map(([a,b])=>[[...X,39],...I.flatMap((i,x)=>J.map((j,y)=>[i,j,K[a[3*x+y]],X[b[3*x+y]]]))]);
 });
 const shared=groups.map(({label})=>[39,...points(label)]);
 const whole=zeroLines.concat(shared,...interior.map(x=>x[0]));
 if(whole.length!==130)throw Error('bad line tally');
 const check=new Set();
 for(const L of whole)for(const [i,x] of L.entries())for(const y of L.slice(i+1))check.add(Math.min(x,y)*40+Math.max(x,y));
 if(check.size!==780)throw Error('chart is not an ambient design');
 return {labels,exterior:zeroLines,shared,interior};
}


function sharedLineModel(M,p,q){
 const pq=(1<<p)|(1<<q);
 const [r,s]=[0,1,2,3].filter(x=>x!==p&&x!==q);
 const vertices=M.labels.flatMap((m,v)=>(m&pq)!==pq&&bits(m)!==1?[v]:[]);
 const idx=new Map(vertices.map((v,i)=>[v,1<<i]));
 const ID=M.exterior.flatMap((L,j)=>L.every(v=>(M.labels[v]&pq)!==pq)?[j]:[]);
 const classes=[p,q,r,s].map(c=>1<<c), cap=[3,3,2,2];
 const byZero=vertices.map(()=>[]);
 const zero=vertices.reduce((m,v)=>m|(M.labels[v]===0?idx.get(v):0),0);
 const dx=(a,b)=>(1<<a)|(1<<b);
 const remain=[dx(p,r),dx(p,s),dx(q,r),dx(q,s),dx(r,s),dx(r,s)].sort((a,b)=>a-b).join(',');
 if(vertices.length!==24||ID.length!==63||bits(zero)!==9)throw Error('wrong symmetric chart type');
 for(const j of ID){
  const L=M.exterior[j];
  const m=L.reduce((z,v)=>z|(idx.get(v)||0),0);
  if(!(m&zero))throw Error('exterior without zeros');
  const counts=classes.map(c=>L.filter(v=>M.labels[v]===c).length);
  const row={j,m,counts};
  for(let z=m&zero;z;z&=z-1)byZero[31-Math.clz32(z&-z)].push(row);
 }
 const all=(1<<vertices.length)-1, rows=[], current=[], tally=[0,0,0,0];
 function rec(m){
  const unused=zero&~m;
  if(!unused){
   if(current.length!==7||tally.join()!==cap.join())return;
   const signatures=vertices.filter((_,i)=>(all^m)&(1<<i)).map(v=>M.labels[v]).sort((a,b)=>a-b).join(',');
   if(signatures===remain)rows.push(current.slice());
   return;
  }
  if(current.length===7)return;
  for(const R of byZero[31-Math.clz32(unused&-unused)]){
   if((R.m&m)||tally.some((n,i)=>n+R.counts[i]>cap[i]))continue;
   current.push(R.j);R.counts.forEach((n,i)=>{tally[i]+=n;});
   rec(m|R.m);
   current.pop();R.counts.forEach((n,i)=>{tally[i]-=n;});
  }
 }
 rec(0);
 return {rows,ID};
}
function directGate({labels,exterior},p,q,short=false){
 const [r,s]=colors.filter(x=>x!==p&&x!==q), P=1<<p,Q=1<<q,R=1<<r,S=1<<s;
 const support=new Uint8Array(81), contactToGroup=new Map(), masks=new Int32Array(40);
 const contacts=[], outside=[];
 let free=0;
 for(let i=0;i<40;i++){
  const label=labels[i];
  if(!(label&P)){masks[i]=1<<free++;continue;}
  if(!(label&Q)){contactToGroup.set(i,contacts.length);contacts.push(label);outside.push([]);}
 }
 if(free!==27||contacts.length!==9)throw Error('wrong direct-gate profile');
 const lm=new Int32Array(16);
 for(let i=0;i<40;i++)lm[labels[i]]|=masks[i];
 const need=[R,Q|R,S,Q|S,R|S];
 if(need.some(l=>bits(lm[l])!==3))throw Error('wrong interior point-group sizes');
 for(const L of exterior){
  let group=-1, mask=0, n=0;
  for(const i of L){if(labels[i]&P){group=contactToGroup.get(i)??-1;n++;}else mask|=masks[i];}
  if(n===1&&group>=0)outside[group].push(mask);
 }
 if(outside.some((a,i)=>a.length!==(contacts[i]===P?9:6)))throw Error('wrong direct tangent profile');
 const usedInside=contacts.map(()=>new Set());
 const rg=contacts.flatMap((l,i)=>l===(P|R)?[i]:[]);
 const sg=contacts.flatMap((l,i)=>l===(P|S)?[i]:[]);
 if(rg.length!==3||sg.length!==3)throw Error('wrong direct contact lanes');
 let rows=0, marked=0, nodes=0;
 const all=(1<<27)-1, path=[];
 for(const rgIndex of rg)for(const sgIndex of sg){
  const groups=outside.map((_,i)=>i).filter(i=>i!==rgIndex&&i!==sgIndex).sort((a,b)=>outside[a].length-outside[b].length);
  function visit(i,used){
   nodes++;
   if(i===7){
    const rem=all^used;
    if(bits(rem&lm[need[4]])!==2||need.slice(0,4).some(l=>bits(rem&lm[l])!==1))return false;
    rows+=2;
    const Rpoints=rem&(lm[R]|lm[Q|R]);for(let c=rem&lm[R|S];c;c&=c-1){const x=Rpoints|(c&-c);usedInside[rgIndex].add(x);usedInside[sgIndex].add(rem^x);}
    for(const k of path)if(!support[k]){support[k]=1;marked++;}
    return short&&marked===63;
   }
   const g=groups[i];
   for(const [k,m] of outside[g].entries())if(!(used&m)){
    path[i]=9*g+k;
    if(visit(i+1,used|m))return true;
   }
   return false;
  }
  if(visit(0,0))return {support,rows,absent:0,nodes,complete:false,usedInside};
 }
 return {support,rows,absent:63-marked,nodes,complete:true,usedInside};
}
const occurrenceCount=108, prelude=30;
function planRows(M,p,q){
 const projected=sharedLineModel(M,p,q);
 const remap=new Map(projected.ID.map((x,i)=>[x,i]));
 const differences=new Map();
 const outside=[0,1,2,3].filter(x=>x!==p&&x!==q);
 const group=Array.from({length:16},(_,k)=>M.labels.flatMap((l,i)=>l===k?[i]:[]));
 const key=(a,b)=>1<<a|1<<b;
 function index(g,x){const i=group[g].indexOf(x);if(i<0)throw Error('missing group point');return i;}
 const rows=projected.rows.map(R=>{
  const occupied=new Set(R.flatMap(id=>M.exterior[id]).filter(v=>bits(M.labels[v])!==1));
  const joint=key(...outside), remainder=group[joint].filter(v=>!occupied.has(v));
  if(remainder.length!==2)throw Error('bad shared group remainder');
  const innerPoints=outside.map(c=>{
   const pGroup=key(p,c), qGroup=key(q,c);
   const X=group[pGroup].filter(v=>!occupied.has(v)),Y=group[qGroup].filter(v=>!occupied.has(v));
   if(X.length!==1||Y.length!==1)throw Error('bad branch group remainder');
   return remainder.map(z=>27*index(pGroup,X[0])+9*index(qGroup,Y[0])+3*index(joint,z));
  });

  const colors=Array.from({length:4},()=>[]);
  for(const id of R)if(id>=prelude){
   for(let j=0;j<2;j++){
    const label=M.labels[M.exterior[id][j+1]];
    colors[31-Math.clz32(label)].push(2*(id-prelude)+j);
   }
  }
  const rules=[];
  for(const [c,A] of colors.entries()){
   if(A.length!==(c===p||c===q?3:2))throw Error('wrong singleton count');
   for(const [i,a] of A.entries())for(const b of A.slice(i+1)){
    const key=occurrenceCount*Math.min(a,b)+Math.max(a,b);
    if(!differences.has(key))differences.set(key,{i:differences.size,a,b});
    rules.push(differences.get(key).i);
   }
  }
  if(rules.length!==8||R.length!==7)throw Error('bad cached row');
  return {rules,ids:R.map(x=>remap.get(x)),slots:R,innerPoints,innerPairs:outside.map(c=>colors[c])};
 });
 return {ID:projected.ID,rows,differences:[...differences.values()],outside};
}
function emitValues(template,cap=Infinity){
 const results=[];
 for(let signs=0;signs<8&&results.length<cap;signs++){
  affineEnumeration(coeffMatrix(template.states,signs),false,sol=>{
   const values=new Uint8Array(occurrenceCount);let at=0;
   for(const [i,{p,L}] of template.states.entries()){
    const a=p===0?1:signs>>(i-3)&1?-1:1;
    for(const [t,Z] of L.entries())for(let k=0;k<Z.length;k++){
     const x=mod(sol[3*i+t]*k+sol[18+3*i+t]);
     const y=mod(a*x+sol[36+i]*t+(p===0?0:sol[42+i-3]));
     values[at++]=x;values[at++]=y;
    }
   }
   if(at!==occurrenceCount)throw Error('bad exterior values');
   results.push(values);
   return results.length===cap;
  });
 }
 return results;
}
function liftExterior(M,values){
 return {...M,exterior:M.exterior.map((L,i)=>i<prelude?L:
  [L[0],L[1]+values[2*(i-prelude)],L[2]+values[2*(i-prelude)+1],L[3]])};
}
function batchBits(values){
 const blocks=Math.ceil(values.length/32);
 const raw=Array.from({length:3*occurrenceCount},()=>new Uint32Array(blocks));
 for(const [i,V] of values.entries())for(let j=0;j<occurrenceCount;j++)raw[3*j+V[j]][i>>>5]|=1<<(i&31);
 return raw.map(T=>{
  let a=0n;
  for(let i=T.length-1;i>=0;i--)a=(a<<32n)|BigInt(T[i]);
  return a;
 });
}
function batchGate(plan,values,markRows=false){
 const bits=batchBits(values);
 const all=(1n<<BigInt(values.length))-1n;
 const diffs=plan.differences.map(({a,b})=>
  all^((bits[3*a]&bits[3*b])|(bits[3*a+1]&bits[3*b+1])|(bits[3*a+2]&bits[3*b+2])));
 const support=plan.ID.map(()=>0n), lifted=markRows?[]:null;
 let rows=0;
 for(const {rules,ids} of plan.rows){
  let alive=all;
  for(const j of rules){alive&=diffs[j];if(!alive)break;}
  if(lifted)lifted.push(alive);
  if(!alive)continue;
  rows++;
  for(const j of ids)support[j]|=alive;
 }
 return {support,pass:support.reduce((x,y)=>x&y,all),rows,lifted,bits};
}
function directIDs(M,p,q,gate,ID){
 const P=1<<p,Q=1<<q;
 const at=M.labels.flatMap((l,i)=>(l&P)&&!(l&Q)?[i]:[]);
 const row=at.map(()=>0);
 const yes=[];
 for(const i of ID){
  const c=M.exterior[i].filter(v=>M.labels[v]&P);
  if(c.length!==1)throw Error('bad literal contact');
  const g=at.indexOf(c[0]);
  if(g<0)throw Error('bad literal edge');
  const k=row[g]++;
  yes.push(gate.support[9*g+k]);
 }
 if(row.some(k=>k!==6&&k!==9))throw Error('bad literal gate indexing');
 return yes;
}


function innerBatch(plan,gate,includeAll=false){
 const support=plan.outside.map(()=>Array(81).fill(0n)), cache=new Map();
 function missing(a,b){
  const key=108*Math.min(a,b)+Math.max(a,b);
  if(!cache.has(key)){
   const x=gate.bits, P=3*a,Q=3*b;
   cache.set(key,[[1,2],[0,2],[0,1]].map(([i,j])=>(x[P+i]&x[Q+j])|(x[P+j]&x[Q+i])));
  }
  return cache.get(key);
 }
 for(const [i,R] of plan.rows.entries()){
  const alive=includeAll?gate.lifted[i]:(gate.lifted[i]&gate.pass);
  if(!alive)continue;
  for(let lane=0;lane<2;lane++){
   const m=missing(...R.innerPairs[lane]);
   for(let v=0;v<3;v++){
    const w=alive&m[v];
    if(!w)continue;
    for(const j of R.innerPoints[lane])support[lane][j+v]|=w;
   }
  }
 }
 return support;
}
function insideSupportsFromLiteral(M,p,q,usedInside){
 const [r,s]=[0,1,2,3].filter(x=>x!==p&&x!==q),P=1<<p,Q=1<<q;
 const at=M.labels.flatMap((l,i)=>(l&P)&&!(l&Q)?[i]:[]);
 const free=M.labels.flatMap((l,i)=>!(l&P)?[i]:[]);
 const group=Array.from({length:16},(_,m)=>M.labels.flatMap((l,i)=>l===m?[i]:[]));
 return [r,s].map(c=>{
  const G=group[P|1<<c], A=group[Q|1<<c],B=group[1<<r|1<<s],C=group[1<<c];
  const out=new Uint8Array(81);
  for(const [k,x] of G.entries())for(const m of usedInside[at.indexOf(x)]){
   const a=A.findIndex(u=>m&(1<<free.indexOf(u))),b=B.findIndex(u=>m&(1<<free.indexOf(u))),d=C.findIndex(u=>m&(1<<free.indexOf(u)));
   if(a<0||b<0||d<0)throw Error('literal interior decoding failed');
   out[27*k+9*a+3*b+d]=1;
  }
  return out;
 });
}


function viability(inside,initial){
 const options=inside.map(S=>oa3.map(([a,b])=>
  a.reduce((m,z,i)=>m&S[9*i+3*z+b[i]],initial)));
 return {options,pass:options.reduce((m,S)=>m&S.reduce((a,b)=>a|b,0n),initial)};
}

function literalTest(mask,ordinal,limit=Infinity,p=0,q=1){
 const M=chartSetup(mask,-1,ordinal), values=emitValues(M,limit);
 if(!values.length)throw Error('test chart empty');
 let timer=Date.now();const plan=planRows(M,p,q), prepared=Date.now()-timer;
 timer=Date.now();const batch=batchGate(plan,values,true), inner=innerBatch(plan,batch,true), viable=viability(inner,batch.pass), batchMs=Date.now()-timer;
 let oldMs=0,pass=0,insidePass=0,oldNodes=0,totalRows=0;
 const counts=new Uint32Array(values.length);
 for(const b of batch.lifted){
  let k=0;
  for(let x=b;x;x>>=32n,k+=32){
   let w=Number(x&0xffffffffn);
   for(;w;w&=w-1)counts[k+31-Math.clz32(w&-w)]+=2;
  }
 }
 for(const [i,v] of values.entries()){
  const x=1n<<BigInt(i);
  const L=liftExterior(M,v);
  timer=Date.now();const guide=directGate(L,p,q);oldMs+=Date.now()-timer;
  oldNodes+=guide.nodes;totalRows+=guide.rows;
  if(!guide.absent)pass++;
  const ext=directIDs(L,p,q,guide,plan.ID);
  if(ext.some((u,j)=>!!u!==!!(batch.support[j]&x))||(!guide.absent)!==!!(batch.pass&x)||guide.rows!==counts[i])throw Error('exterior support or count mismatch');
  const inside=insideSupportsFromLiteral(L,p,q,guide.usedInside);
  if(!guide.absent){
   let survives=true;
   for(let lane=0;lane<2;lane++){
    let any=false;
    for(const [j,[a,b]] of oa3.entries()){
     const v=a.every((z,k)=>inside[lane][9*k+3*z+b[k]]);
     if(v!==!!(viable.options[lane][j]&x))throw Error('different possible interiors');
     any||=v;
    }
    survives&&=any;
   }
   if(survives)insidePass++;
   if(survives!==!!(viable.pass&x))throw Error('different inside gate decision');
  }
  for(let lane=0;lane<2;lane++)for(let j=0;j<81;j++){
   if(!!inside[lane][j]!==!!(inner[lane][j]&x))throw Error('interior support mismatch');
  }
 }
 return {mask,ordinal,p,q,n:values.length,projected:plan.rows.length,pairs:plan.differences.length,pass,insidePass,oldNodes,totalRows,prepared,batchMs,oldMs};
}


function pgControl(){
 const PG=setup(0), ids=[];
 for(let i=0;i<4;i++)ids.push(1<<i);
 const order=[0,...ids];
 for(let p=0;p<4;p++)for(let q=p+1;q<4;q++)order.push(15^(1<<p|1<<q));
 order.push(15);
 const rank=order.flatMap(m=>PG.labels.flatMap((l,i)=>l===m?[i]:[]));
 const labels=rank.map(i=>PG.labels[i]);
 const PGmap=new Map(rank.map((v,j)=>[v,j]));
 const literal=PG.exterior.map(L=>L.map(v=>PGmap.get(v)));
 const radial=literal.filter(L=>L.includes(39));
 const twos=literal.filter(L=>!L.includes(39)&&L.filter(v=>v<9).length===2);
 const next=literal.filter(L=>!L.includes(39)&&L.filter(v=>v<9).length===1).map(L=>{
  const S=L.filter(v=>v>=9&&v<21).sort((a,b)=>a-b);
  return [L.find(v=>v<9),...S,L.find(v=>v>=21)];
 });
 if(radial.length!==3||twos.length!==27||next.length!==54)throw Error('PG ordering');
 const values=Uint8Array.from(next.flatMap(L=>L.slice(1,3).map(v=>(v-9)%3)));
 const exterior=radial.concat(twos,next.map(L=>[L[0],L[1]-(L[1]-9)%3,L[2]-(L[2]-9)%3,L[3]]));
 for(let p=0;p<4;p++)for(let q=p+1;q<4;q++){
  const P=planRows({labels,exterior},p,q), G=batchGate(P,[values],true), I=innerBatch(P,G,true);
  if(G.pass!==1n||viability(I,G.pass).pass!==1n)throw Error('PG needs a positive control');
  const M={labels,exterior:radial.concat(twos,next)}, exact=directGate(M,p,q);
  if(exact.absent||exact.rows!==2*G.rows)throw Error('PG projected data differ');
  const S=insideSupportsFromLiteral(M,p,q,exact.usedInside);
  if(S.some((u,i)=>u.some((a,j)=>!!a!==!!I[i][j])))throw Error('PG interior support differs');
 }
}


function run(){
 pgControl();
 const jobs=[
  {mask:[29387,5637428,128550912],n:512,pass:176,inside:0},
  {mask:[29387,5931316,128257024],n:512,pass:112,inside:0},
  {mask:[29387,111379460,22808880],n:512,pass:0,inside:0},
  {mask:[29387,22741284,111447056],n:64,pass:0,inside:0},
  {mask:[22070433,69802250,42345044],n:32,pass:32,inside:10},
  {mask:[29145,21138470,113050112],n:16,pass:0,inside:0},
  {mask:[276122,16976229,116965376],n:256,pass:0,inside:0},
  {mask:[287635,3343468,130586624],n:2,pass:0,inside:0}
 ];
 let n=0,pass=0,insidePass=0,prepared=0,batchMs=0,oldMs=0;
 for(const [i,j] of jobs.entries()){
  const r=literalTest(j.mask,0,i===4?32:Infinity);
  if(r.n!==j.n||r.pass!==j.pass||r.insidePass!==j.inside)throw Error('fixture tally changed');
  n+=r.n;pass+=r.pass;insidePass+=r.insidePass;
  prepared+=r.prepared;batchMs+=r.batchMs;oldMs+=r.oldMs;
  console.log(r);
 }
 console.log({n,pass,insidePass,prepared,batchMs,oldMs});
}

module.exports={planRows,batchGate,innerBatch,insideSupportsFromLiteral,directIDs,viability};
