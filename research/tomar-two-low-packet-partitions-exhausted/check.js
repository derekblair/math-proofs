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
// Independent exact grid census: build edge-matching partitions first
// rather than place the nine labels in grid cells.
function partitionGrids(mask){
 const ids=E.flatMap((_,i)=>(mask>>i&1)?[i]:[]);
 const partitions=[];
 const compatible=(a,b,c)=>new Set([a,b,c].flatMap(i=>E[i])).size===6;
 function visit(rem,path){
  if(!rem.length){partitions.push(path);return;}
  for(let j=1;j<rem.length;j++)for(let k=j+1;k<rem.length;k++){
   const trip=[rem[0],rem[j],rem[k]];
   if(compatible(...trip))visit(rem.filter((_,i)=>i!==0&&i!==j&&i!==k),path.concat([trip]));
  }
 }
 visit(ids,[]);
 return partitions.flatMap(R=>partitions.filter(C=>R.every(r=>C.every(c=>r.filter(i=>c.includes(i)).length===1)))
   .map(C=>[R,C]));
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

function chartVisit(masks,ordinal,consume){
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
 const prelude=zeroLines.slice();
 let cache=null;
 function interiors(){
  return cache ??= [0,1,2,3].map(p=>{
  const X=points(1<<p);
  const [I,J,K]=[0,1,2,3].filter(q=>q!==p).map(q=>points(1<<p|1<<q));
  return oa3.map(([a,b])=>[[...X,39],...I.flatMap((i,x)=>J.map((j,y)=>[i,j,K[a[3*x+y]],X[b[3*x+y]]]))]);
 });
 }
 const shared=groups.map(({label})=>[39,...points(label)]);
 const counts=[];
 for(let chosenSigns=0;chosenSigns<8;chosenSigns++){
  const count=affineEnumeration(coeffMatrix(states,chosenSigns),false,sol=>{
   const zeroLines=prelude.slice();
 for(const [i,{p,q,L}] of states.entries()){
  const a=p===0?1:chosenSigns>>(i-3)&1?-1:1;
  for(const [t,Z] of L.entries())for(const [k,z] of Z.entries()){
   const x=mod(sol[3*i+t]*k+sol[18+3*i+t]);
   const y=mod(a*x+sol[36+i]*t+(p===0?0:sol[42+i-3]));
   zeroLines.push([z,9+3*p+x,9+3*q+y,21+3*i+t]);
  }
 }
   if(crosscheck){
    const sig=pairSignature(zeroLines.concat(shared,...interiors().map(g=>g[0])));
    if(sig.split(',').length!==780)throw Error('emitted exterior lacked full pair coverage');
   }
   consume({labels,exterior:zeroLines,shared,get interior(){return interiors();}},chosenSigns);
   return false;
  }).ways;
  counts.push(count);
 }
 if(crosscheck && literalCount(states).some((c,i)=>c!==counts[i]))
  throw Error("independent one-zero sign count disagreement");
 return counts;
}

// Exact union-of-interiors support, without building or consulting any TD.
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
 const rg=contacts.flatMap((l,i)=>l===(P|R)?[i]:[]);
 const sg=contacts.flatMap((l,i)=>l===(P|S)?[i]:[]);
 if(rg.length!==3||sg.length!==3)throw Error('wrong direct contact lanes');
 let rows=0, marked=0, nodes=0;
 const all=(1<<27)-1, path=[];
 for(const x of rg)for(const y of sg){
  const groups=outside.map((_,i)=>i).filter(i=>i!==x&&i!==y).sort((a,b)=>outside[a].length-outside[b].length);
  function visit(i,used){
   nodes++;
   if(i===7){
    const rem=all^used;
    if(bits(rem&lm[need[4]])!==2||need.slice(0,4).some(l=>bits(rem&lm[l])!==1))return false;
    rows+=2;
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
  if(visit(0,0))return {support,rows,absent:0,nodes,complete:false};
 }
 return {support,rows,absent:63-marked,nodes,complete:true};
}
function lifted(M,p,q,copy=true){
 const [r,s]=[0,1,2,3].filter(x=>x!==p&&x!==q);
 const free=M.labels.map((m,i)=>[m,i]).filter(([m])=>!(m>>p&1));
 const mask=new Map(free.map(([,v],i)=>[v,1<<i])), all=(1<<27)-1;
 const contacts=M.labels.map((m,i)=>[m,i]).filter(([m])=>(m>>p&1)&&!(m>>q&1));
 const group=new Map(contacts.map(([,v],i)=>[v,i]));
 const outside=contacts.map(()=>[]);
 const inside=contacts.map(()=>new Map());
 const tangent=L=>{
  const c=L.filter(v=>M.labels[v]>>p&1);
  if(c.length!==1||!group.has(c[0]))return;
  return [group.get(c[0]),L.reduce((m,v)=>m|(mask.get(v)||0),0)];
 };
 for(const L of M.exterior){
  const z=tangent(L);if(z)outside[z[0]].push(z[1]);
 }
 const family=[r,s].map(j=>contacts.flatMap(([m],i)=>m===(1<<p|1<<j)?[i]:[]));
 for(const [lane,j] of [r,s].entries())for(const [k,option] of M.interior[j].entries()){
  const seen=family[lane].map(()=>0);
  for(const L of option){
   const z=tangent(L);
   if(!z)continue;
   const [g,m]=z, c=family[lane].indexOf(g);
   if(c<0)throw Error('interior outside branch');
   if(!inside[g].has(m))inside[g].set(m,[]);
   inside[g].get(m).push([k,seen[c]++]);
  }
  if(seen.join()!=='3,3,3')throw Error('interior tangent tally');
 }
 for(const lane of family)for(const group of lane){
  const bucket=inside[group];
  if(bucket.size!==27||[...bucket.values()].some(a=>a.length!==8||new Set(a.map(e=>e[0])).size!==8))
   throw Error("bad concrete inside support multiplicity");
 }
 if(outside.some((a,i)=>a.length!==(contacts[i][0]===(1<<p)?9:6)))throw Error('exterior tangent tally');
 const freeMask=labels=>free.reduce((m,[label,v])=>labels.includes(label)?m|mask.get(v):m,0);
 const exclusiveR=freeMask([1<<r,1<<q|1<<r]), shared=freeMask([1<<r|1<<s]);
 const pop=bits;
 const source=copy?Array.from({length:72*72},()=>[]):[];
 const path=new Array(9),support=new Uint8Array(81);
 let nodes=0,leaf=0,fullRows=0;
 for(const gr of family[0])for(const gs of family[1]){
  const eligible=outside.map((_,i)=>i).filter(i=>i!==gr&&i!==gs).sort((a,b)=>outside[a].length-outside[b].length);
  function visit(i,used){
   nodes++;
   if(i===eligible.length){
    leaf++;
    const residue=all^used, R=residue&exclusiveR, choices=residue&shared;
    if(pop(R)!==2||pop(choices)!==2)return;
    for(let C=choices;C;C&=C-1){
     const rm=R|(C&-C), sm=residue^rm, a=inside[gr].get(rm), b=inside[gs].get(sm);
     if(!a||!b)continue;
     fullRows++;for(const i of eligible)support[path[i]]=1;
     if(!copy)continue;
     for(const [ca,ia] of a)for(const [cb,ib] of b){
      path[gr]=9*gr+6+ia;path[gs]=9*gs+6+ib;
      source[72*ca+cb].push(path.slice());
     }
    }
    return;
   }
   const g=eligible[i];
   for(const [k,m] of outside[g].entries())if(!(m&used)){path[g]=9*g+k;visit(i+1,used|m);}
  }
  visit(0,0);
 }
 return {source,nodes,leaf,fullRows,outside,inside,support};
}
function exactRows(rows){
 const byBlock=Array.from({length:81},()=>[]);
 for(const row of rows)for(const entry of row)byBlock[entry].push(row);
 if(byBlock.some(a=>!a.length))return false;
 const used=new Uint8Array(81);
 function cover(i){
  if(i===9)return true;
  let best=null;
  for(let b=0;b<81;b++)if(!used[b]){
   const next=byBlock[b].filter(row=>row.every(x=>!used[x]));
   if(!next.length)return false;
   if(!best||next.length<best.length)best=next;
   if(best.length===1)break;
  }
  for(const row of best){
   for(const x of row)used[x]=1;
   if(cover(i+1))return true;
   for(const x of row)used[x]=0;
  }
  return false;
 }
 return cover(0);
}
const fixtures=[
 {packet:null,scan:1},
 {packet:[29131,117178372,17010224],scan:32},
 {packet:[29131,691764,133496832],scan:32},
 {packet:[276122,16976229,116965376],scan:256},
 {packet:[287635,3343468,130586624],scan:2},
];
const pointPair=(a,b)=>Math.min(a,b)*40+Math.max(a,b);
function pairSignature(lines){
 const s=new Set();
 for(const L of lines){
  if(L.length!==4||new Set(L).size!==4||L.some(x=>!Number.isInteger(x)||x<0||x>=40))
   throw Error('malformed four-point line');
  for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
   const k=pointPair(L[a],L[b]);
   if(s.has(k))throw Error('repeated pair in supplied line family');
   s.add(k);
  }
 }
 return [...s].sort((a,b)=>a-b).join(',');
}
function assertPacket(P){
 if(P.length!==3||P.some(m=>bits(m)!==9 || m<0 || m>=1<<27) ||
     (P[0]&P[1])||(P[1]&P[2])||(P[0]&P[2])||((P[0]|P[1]|P[2])!==((1<<27)-1)))
  throw Error("packet coverage/disjointness violation");
 for(const m of P)for(let c=0;c<3;c++)
  if(E.every(([a,b],i)=>!(m>>i&1)||(Math.floor(a/3)!==c&&Math.floor(b/3)!==c)))
   throw Error("concentrated packet");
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

const crosscheck=!process.argv.includes('--fast');
function auditedGate(M){
 const round=directGate(M,0,1,!crosscheck);
 if(crosscheck){
  const ref=lifted(M,0,1,false);
  if(!round.complete||round.rows!==ref.fullRows||
     round.support.some((b,i)=>b!==ref.support[i]))
   throw Error('direct/lookup support or geometric row mismatch');
 }
 return round.absent;
}
const PG=setup(0);
if(auditedGate(PG)!==0)throw Error('PG positive lost');
if(crosscheck&&lifted(PG,0,1,true).source.filter(exactRows).length!==3)
 throw Error('PG positive fallback mismatch');
for(const {packet} of fixtures.slice(3)){
 assertPacket(packet);
 const sizes=packet.map(m=>{
  const P=packets(m), norm=a=>a.map(o=>JSON.stringify(o)).sort().join('|');
  if(crosscheck && norm(P)!==norm(partitionGrids(m)))
   throw Error("independent literal grid signature disagreement");
  return P.length;
 }), N=sizes.reduce((a,b)=>a*b,1);
 let total=0, cheap=0, fallback=0, survivors=0;
 for(let ordinal=0;ordinal<N;ordinal++){
  let absentMin=64, absentMax=-1, seen=0, localFallback=0, localSurvivor=0;
  const signs=chartVisit(packet,ordinal,M=>{
   seen++;
   // A missing tangent is a certificate for every interior pair.
   const absent=auditedGate(M);
   absentMin=Math.min(absentMin,absent);absentMax=Math.max(absentMax,absent);
   if(absent){cheap++;return;}
   localFallback++;
   const rows=lifted(M,0,1,true).source;
   if(rows.some(exactRows))localSurvivor++;
  });
  if(seen!==signs.reduce((a,b)=>a+b,0))throw Error('emitter count mismatch');
  total+=seen;fallback+=localFallback;survivors+=localSurvivor;
  console.log(JSON.stringify({packet,ordinal,signs,seen,absentMin:seen?absentMin:null,absentMax:seen?absentMax:null,localFallback,localSurvivor}));
 }
 console.log(JSON.stringify({packet,sizes,placements:N,total,cheap,fallback,survivors}));
}
