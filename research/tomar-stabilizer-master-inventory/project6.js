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
const rectCache=new Map();
function packets(mask){
 if(rectCache.has(mask))return rectCache.get(mask);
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
 rec(0,[]);const out=[...s.values()];rectCache.set(mask,out);return out;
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


function projectedRows(M,p,q,stopOnSupport=false){
 const [r,s]=[0,1,2,3].filter(x=>x!==p&&x!==q);
 const type=(a,b)=>1<<a|1<<b;
 const free=M.labels.map((m,i)=>[m,i]).filter(([m])=>!(m>>p&1)&&bits(m)!==1);
 const pos=new Map(free.map(([,v],i)=>[v,1<<i])), all=(1<<18)-1;
 if(free.length!==18)throw Error('bad projected free set');
 const masks=[type(q,r),type(q,s),type(r,s)].map(m=>free.reduce((a,[j,x])=>a|(j===m?pos.get(x):0),0));
 const depth=M.labels.flatMap((m,v)=>m===type(p,r)||m===type(p,s)?[v]:[]);
 const groups=depth.map(()=>[]);
 const pool=[], tangents=[];
 for(const L of M.exterior){
  const contacts=L.filter(v=>M.labels[v]>>p&1);
  if(contacts.length!==1||M.labels[contacts[0]]>>q&1)continue;
  const c=contacts[0], m=L.reduce((x,v)=>x|(pos.get(v)||0),0);
  const single=L.filter(v=>v!==c&&bits(M.labels[v])===1).map(v=>M.labels[v]);
  const doses=[q,r,s].map(x=>single.filter(a=>a===(1<<x)).length);
  const t={id:tangents.length,m,doses};
  tangents.push(t);
  if(bits(M.labels[c])===1)pool.push(t);else groups[depth.indexOf(c)].push(t);
 }
 if(pool.length!==27||groups.some(x=>x.length!==6)||tangents.length!==63)throw Error('bad projection tally');
 const first=depth.map((v,i)=>M.labels[v]===type(p,r)?i:-1).filter(x=>x>=0);
 const second=depth.map((v,i)=>M.labels[v]===type(p,s)?i:-1).filter(x=>x>=0);
 const caps=[3,2,2], rows=[], choices=[];
 const support=new Uint8Array(63);
 let nMarked=0;
 const bins=Array.from({length:64},()=>[]);
 // For every choice of three singleton tangents, preserve the actual tangent identities.
 for(let a=0;a<pool.length;a++)for(let b=a+1;b<pool.length;b++)for(let c=b+1;c<pool.length;c++){
  const A=pool[a],B=pool[b],C=pool[c];
  if((A.m&B.m)||(A.m&C.m)||(B.m&C.m))continue;
  const d=caps.map((_,i)=>A.doses[i]+B.doses[i]+C.doses[i]);
  if(d.some((v,i)=>v>caps[i]))continue;
  bins[d[0]+4*d[1]+16*d[2]].push({m:A.m|B.m|C.m,lines:[A.id,B.id,C.id]});
 }
 for(const a of first)for(const b of second){
  const active=groups.filter((_,j)=>j!==a&&j!==b);
  function search(i,m,d){
   if(i===active.length){
    const needed=caps.map((cap,j)=>cap-d[j]);
    for(const item of bins[needed[0]+4*needed[1]+16*needed[2]]){
     if(item.m&m)continue;
     const rem=all^(m|item.m);
     if(bits(rem)!==4||bits(rem&masks[0])!==1||bits(rem&masks[1])!==1||bits(rem&masks[2])!==2)continue;
     const row=choices.concat(item.lines);
     rows.push(row);
     for(const j of row)if(!support[j]){support[j]=1;nMarked++;}
     if(stopOnSupport&&nMarked===63)return true;
    }
    return;
   }
   for(const t of active[i]){
    if(t.m&m)continue;
    const next=d.map((v,j)=>v+t.doses[j]);
    if(next.some((v,j)=>v>caps[j]))continue;
    choices.push(t.id);if(search(i+1,m|t.m,next))return true;choices.pop();
   }
  }
  if(search(0,0,[0,0,0]))return {rows,support,tangents,pool,groups};
 }
 return {rows,support,tangents,pool,groups};
}
function projectedCover(rows,limit=100000){
 const bit=x=>1n<<BigInt(x);
 const used=rows.map(row=>row.reduce((s,j)=>s|bit(j),0n));
 const all=(1n<<63n)-1n;
 const contains=Array.from({length:63},()=>[]);
 for(const [i,row] of rows.entries())for(const x of row)contains[x].push(used[i]);
 let visits=0,unknown=false;
 function cover(U){
  if(U===all)return true;
  if(++visits>limit){unknown=true;return false;}
  let best=null;
  for(let x=0;x<63;x++)if(!(U&bit(x))){
   const next=contains[x].filter(R=>!(R&U));
   if(!next.length)return false;
   if(!best||best.length>next.length)best=next;
   if(best.length===1)break;
  }
  for(const R of best){
   if(cover(U|R))return true;
   if(unknown)return false;
  }
  return false;
 }
 if(cover(0n))return {result:true,visits};
 return {result:unknown?null:false,visits};
}


function byZeroRows(M,p,q){
 const [r,s]=[0,1,2,3].filter(x=>x!==p&&x!==q);
 const free=M.labels.map((m,i)=>[m,i]).filter(([m])=>!(m>>p&1)&&bits(m)!==1);
 const pos=new Map(free.map(([,v],i)=>[v,1<<i]));
 const all=(1<<free.length)-1;
 const zeroMask=free.reduce((a,[m,v])=>a|(m?0:pos.get(v)),0);
 const branches=[r,s].map(a=>(1<<p)|(1<<a));
 const limits=[3,2,2];
 const choices=[];
 for(const L of M.exterior){
  const c=L.filter(x=>(M.labels[x]>>p)&1);
  if(c.length!==1||((M.labels[c[0]]>>q)&1))continue;
  const outside=L.filter(x=>x!==c[0]);
  const m=outside.reduce((a,v)=>a|(pos.get(v)||0),0);
  const counts=[q,r,s].map(a=>outside.filter(v=>M.labels[v]===(1<<a)).length);
  choices.push({x:c[0],m,counts,type:branches.indexOf(M.labels[c[0]])+1,id:choices.length});
 }
 const by=free.map((_,i)=>choices.filter(a=>a.m&(1<<i)));
 const steps=[0,0,0],depthContacts=new Set(),counts=[0,0,0],used=[],rows=[];
 function recurse(m){
  const remaining=zeroMask&~m;
  if(!remaining){
   if(steps.join()!=='3,2,2'||counts.join()!==limits.join())return;
   const labels=free.filter((_,i)=>(all&~m)&(1<<i)).map(([label])=>label).sort((a,b)=>a-b);
   const expected=[(1<<q)|(1<<r),(1<<q)|(1<<s),(1<<r)|(1<<s),(1<<r)|(1<<s)].sort((a,b)=>a-b);
   if(labels.join()===expected.join())rows.push(used.slice());
   return;
  }
  const first=31-Math.clz32(remaining&-remaining);
  for(const a of by[first]){
   if((m&a.m)||steps[a.type]>=limits[a.type]||counts.some((u,i)=>u+a.counts[i]>limits[i]))continue;
   if(a.type&&depthContacts.has(a.x))continue;
   steps[a.type]++;
   if(a.type)depthContacts.add(a.x);
   counts.forEach((_,i)=>{counts[i]+=a.counts[i];});
   used.push(a.id);
   recurse(m|a.m);
   used.pop();
   counts.forEach((_,i)=>{counts[i]-=a.counts[i];});
   if(a.type)depthContacts.delete(a.x);
   steps[a.type]--;
  }
 }
 recurse(0);
 return rows;
}
function rowSignature(rows){
 return rows.map(row=>row.slice().sort((a,b)=>a-b).join(',')).sort().join('|');
}


function matchPairs(mask){
 const edges=E.map((_,i)=>i).filter(i=>mask>>i&1), groups=[];
 const match=A=>new Set(A.flatMap(i=>E[i])).size===6;
 function rec(left,prefix){
  if(!left.length){groups.push(prefix);return;}
  for(let i=1;i<left.length;i++)for(let j=i+1;j<left.length;j++){
   const chunk=[left[0],left[i],left[j]];
   if(match(chunk))rec(left.filter((_,k)=>k!==0&&k!==i&&k!==j),prefix.concat([chunk]));
  }
 }
 rec(edges,[]);
 return groups.flatMap(A=>groups.filter(B=>A.every(row=>B.every(col=>row.filter(e=>col.includes(e)).length===1))).map(B=>[A,B]));
}
function verifyPacket(mask){
 if(mask.reduce((a,b)=>a|b,0)!==(1<<27)-1||mask.some((x,i)=>bits(x)!==9||mask.some((y,j)=>i!==j&&(x&y))))throw Error('invalid packet partition');
 for(const m of mask){
  if([0,1,2].some(g=>E.every(([a,b],e)=>!(m>>e&1)||(Math.floor(a/3)!==g&&Math.floor(b/3)!==g))))throw Error('concentrated packet in nonconcentrated fixture');
  const norm=a=>a.map(x=>JSON.stringify(x)).sort().join('|');
  if(norm(matchPairs(m))!==norm(packets(m)))throw Error('grid algorithms disagree');
 }
}


const perms3=perm;
function canon(masks){
 const ids=new Map(E.map(([a,b],i)=>[9*a+b,i]));
 const hash=(a,b)=>9*Math.min(a,b)+Math.max(a,b);
 const known=new Set();
 for(const G of perms3)for(const X of perms3)for(const Y of perms3)for(const Z of perms3){
  const local=[X,Y,Z];
  const T=V.map(i=>3*G[Math.floor(i/3)]+local[Math.floor(i/3)][i%3]);
  const mapped=E.map(([a,b])=>ids.get(hash(T[a],T[b])));
  const image=masks.map(m=>mapped.reduce((v,j,e)=>v|(m>>e&1)<<j,0)).sort((a,b)=>a-b).join(',');
  known.add(image);
 }
 return {canonical:[...known].sort()[0],orbitSize:known.size};
}


const samples=[[[29131,691764,133496832],16384],[[45938,42140813,92030976],0],[[276122,16976229,116965376],256],[[287635,3343468,130586624],2],[[288440,3342663,130586624],0],[[304339,42599212,91314176],0],[[320402,10030093,123867232],0],[[337253,101745306,32135168],0],[[792220,21129251,112296256],0],[[796444,21121187,112300096],0],[[799656,83987463,49430608],0],[[811700,84051019,49355008],0],[[815778,102796301,30605648],0],[[828308,43123787,90265632],0],[[829556,21168523,112219648],0],[[830256,42075335,91312136],0],[[895080,17974407,115348240],0],[[1843996,21055587,111318144],0],[[2627000,18031111,113559616],0],[[2634600,26264595,105318532],0],[[2638712,43033607,88545408],0],[[2643100,4622627,126952000],0],[[2644146,13697805,117875776],0],[[2659621,101001290,30556816],0],[[2672805,51839050,79705872],0],[[2892972,58886211,72438544],0],[[2902188,109122067,22193472],0],[[3679532,29411409,101126786],0]];
const old=[[276122,16976229,116965376],[287635,3343468,130586624]];
const newFamilies=[[29131,117178372,17010224],[29131,691764,133496832]];
function maskImage(m,pi){
 let u=0;
 for(let i=0;i<4;i++)if(m>>i&1)u|=1<<pi[i];
 return u;
}
function pairClass(A,B){return [A,B].sort((a,b)=>a-b).join(',');}
function auditPlaneAction(M,p,q){
 const base=labelPairs.map(C=>pairClass(...C.map(([a,b])=>(1<<a)|(1<<b))));
 const permuted=new Set(), reference=rowSignature(projectedRows(M,p,q).rows);
 for(const pi of perms(4)){
  const classMap=base.map(k=>{
   const [a,b]=k.split(',').map(Number);
   return base.indexOf(pairClass(maskImage(a,pi),maskImage(b,pi)));
  });
  if(new Set(classMap).size!==3||classMap.some(i=>i<0))throw Error('bad plane action');
  permuted.add(classMap.join(','));
  const X={...M,labels:M.labels.map(m=>maskImage(m,pi))};
  if(rowSignature(projectedRows(X,pi[p],pi[q]).rows)!==reference)
   throw Error('projection is not plane-equivariant');
 }
 if(permuted.size!==6)throw Error('plane action not onto S3');
}
function literalPGProjections(M,p,q,projected){
 const rands = new Set(projected.rows.map(row=>row.slice().sort((a,b)=>a-b).join(',')));
 const inP=v=>M.labels[v]>>p&1;
 const isContact=v=>inP(v)&&!(M.labels[v]>>q&1);
 const contacts=M.labels.flatMap((_,i)=>isContact(i)?[i]:[]), byContact=new Map(contacts.map(v=>[v,[]]));
 const freePts=M.labels.flatMap((_,i)=>inP(i)?[]:[i]), pos=new Map(freePts.map((v,i)=>[v,1<<i]));
 const LKey=L=>L.slice().sort((a,b)=>a-b).join(',');
 const ext=M.exterior.filter(L=>{const C=L.filter(inP);return C.length===1&&isContact(C[0]);});
 const extID=new Map(ext.map((L,i)=>[LKey(L),i]));
 if(extID.size!==63)throw Error('concrete PG exterior identity mismatch');
 for(const L of blocks){
  const C=L.filter(inP);
  if(C.length!==1||!isContact(C[0]))continue;
  byContact.get(C[0]).push({m:L.reduce((a,i)=>a|(pos.get(i)??0),0),id:extID.get(LKey(L))??-1});
 }
 if([...byContact.values()].some(x=>x.length!==9))throw Error('concrete PG tangent degree mismatch');
 let total=0;
 const path=[];
 function visit(i,m){
  if(i===9){
   const proj=path.filter(id=>id>=0).sort((a,b)=>a-b);
   if(proj.length!==7||m!==((1<<27)-1)||!rands.has(proj.join(',')))
    throw Error('a concrete PG row failed to project');
   total++;return;
  }
  for(const a of byContact.get(contacts[i]))if(!(a.m&m)){
   path[i]=a.id;visit(i+1,m|a.m);
  }
 }
 visit(0,0);
 if(total===0)throw Error('vacuous concrete PG control');
 return total;
}

function run(quick=false,skipAffine=false){
 const ordinals=new Set([...newFamilies,...old].map(x=>canon(x).canonical));
 if(ordinals.size!==4)throw Error('packet families are not distinct');
 const pg=setup(0), concretePG=[];
 for(let p=0;p<4;p++)for(let q=0;q<4;q++)if(p!==q){
  const g=projectedRows(pg,p,q);
  if(g.rows.length!==10368||g.support.some(x=>!x)||
     rowSignature(g.rows)!==rowSignature(byZeroRows(pg,p,q))||
     projectedCover(g.rows,10000).result!==true)throw Error('invalid PG positive control');
  concretePG.push(literalPGProjections(pg,p,q,g));
 }
 console.log(JSON.stringify({concretePG}));
 let chartCount=0,unsupported=0;
 const families=quick?[...newFamilies,...old]:[newFamilies[0],...samples.map(x=>x[0])];
 for(const mask of families){
  verifyPacket(mask);
  const n=mask.map(x=>packets(x).length).reduce((a,b)=>a*b,1);
  const missing=[],counts=[];
  for(let k=0;k<n;k++){
   const M=chartSetup(mask,-1,k),g=projectedRows(M,0,1),h=byZeroRows(M,0,1);
   if(rowSignature(g.rows)!==rowSignature(h))throw Error('independent rows disagree');
   const absent=g.support.filter(x=>!x).length;
   missing.push(absent);
   if(newFamilies.some(m=>String(m)===String(mask))){
    if(!k)auditPlaneAction(M,0,1);
    if(n!==8 || absent!==(String(mask)===String(newFamilies[0])?2:3))
     throw Error('scoped exclusion count mismatch');
    if(skipAffine)continue;
    const ways=Array.from({length:8},(_,sign)=>affineEnumeration(coeffMatrix(M.states,sign)).ways).reduce((a,b)=>a+b,0);
    if(ways!==16384||absent===0)throw Error('unexpected high count or missing support');
    counts.push(ways);
   }
  }
  const excluded=missing.filter(x=>x>0).length;
  chartCount+=n;unsupported+=excluded;
  console.log({mask,n,excluded,minMissing:Math.min(...missing),maxMissing:Math.max(...missing),
    ...counts.length&&{affine:counts.reduce((x,y)=>x+y,0)}});
 }
 console.log({chartCount,unsupported});
}


const fs=require('node:fs');
const input=fs.readFileSync(process.argv[2]||'CANON-RAW.log','utf8').split('\n').filter(l=>l.startsWith('{"packet"')).map(JSON.parse).filter(x=>x.automorphism===3);
const dirs=colors.flatMap(p=>colors.filter(q=>p<q).map(q=>[p,q]));
const tags=labelPairs.map(C=>C.map(([a,b])=>(1<<a)|(1<<b)));
function fullCharts(mask){
 verifyPacket(mask);
 const grids=mask.map(packets);
 const lens=grids.map(g=>g.length), size=lens.reduce((a,b)=>a*b,1);
 const index=grids.map(A=>new Map(A.map((g,i)=>[JSON.stringify(g),i])));
 const id=(a,b)=>9*Math.min(a,b)+Math.max(a,b), edges=new Map(E.map(([a,b],i)=>[id(a,b),i]));
 const placements=Array.from({length:size},(_,i)=>[Math.floor(i/(lens[1]*lens[2])),Math.floor(i/lens[2])%lens[1],i%lens[2]]);
 const toId=c=>(c[0]*lens[1]+c[1])*lens[2]+c[2];
 const norm=R=>R.map(a=>a.slice().sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]);
 const actions=[];
 let zeroStab=0;
 for(const G of perm)for(const X of perm)for(const Y of perm)for(const Z of perm){
  const local=[X,Y,Z], T=V.map(i=>3*G[Math.floor(i/3)]+local[Math.floor(i/3)][i%3]);
  const g=E.map(([a,b])=>edges.get(id(T[a],T[b])));
  const dest=mask.map(m=>mask.indexOf(g.reduce((u,j,i)=>u|((m>>i&1)<<j),0)));
  if(dest.some(j=>j<0))continue;
  zeroStab++;
  for(const pi of perms(4)){
   if(tags.some(([a],j)=>!tags[dest[j]].includes(maskImage(a,pi))))continue;
   const maps=grids.map((A,j)=>A.map(([R,C])=>{
    const pair=[R,C].map(W=>norm(W.map(x=>x.map(e=>g[e]))));
    if(maskImage(tags[j][0],pi)===tags[dest[j]][1])pair.reverse();
    const a=index[dest[j]].get(JSON.stringify(pair));
    if(a===undefined)throw Error('grid action missed target');
    return a;
   }));
   actions.push({dest,maps,pi});
  }
 }
 if(actions.length!==4*zeroStab)throw Error('missing or extra compatible plane relabeling');
 const orbitSeen=new Set(), reps=[];
 for(const [i,c] of placements.entries()){
  if(orbitSeen.has(i))continue;
  const same=[], images=new Set();
  for(const {dest,maps,pi} of actions){
   const m=[];
   for(let j=0;j<3;j++)m[dest[j]]=maps[j][c[j]];
   const k=toId(m);images.add(k);
   if(k===i)same.push(pi);
  }
  if(!images.has(i)||[...images].some(k=>k<i||orbitSeen.has(k)))throw Error('invalid chart orbit traversal');
  if(same.length*images.size!==actions.length)throw Error('bad chart stabilizer');
  for(const k of images)orbitSeen.add(k);
  const dseen=new Set(), orientations=[];
  for(const [p,q] of dirs){
   const id=4*p+q;
   if(dseen.has(id))continue;
   orientations.push([p,q]);
   for(const pi of same)dseen.add(4*Math.min(pi[p],pi[q])+Math.max(pi[p],pi[q]));
  }
  if(dseen.size!==6)throw Error('unordered-line action not exhaustive');
  reps.push({ordinal:i,orientations,physical:images.size});
 }
 if(orbitSeen.size!==size)throw Error('literal placement coverage failed');
 return {zeroStab,reps,lens,physical:size};
}
const selected=input;
if(input.length!==101||new Set(input.map(x=>canon(x.packet).canonical)).size!==101||selected.length!==101||selected.reduce((n,x)=>n+x.n,0)!==2486)
 throw Error('canonical input scope mismatch');
let chartCount=0, physicalCount=0, dirsChecked=0, nSupport=0, nCover=0,nPass=0;
const directWhole=[];
for(const {packet,n,automorphism} of selected){
 const F=fullCharts(packet);
 if(F.zeroStab!==automorphism||F.reps.length!==n)throw Error('direct chart orbit census discrepancy');
 chartCount+=n; physicalCount+=F.physical;
 const flags=[];
 for(const {ordinal,orientations,physical} of F.reps){
  const M=chartSetup(packet,-1,ordinal);
  let why=null;
  for(const [p,q] of orientations){
   dirsChecked++;
   const thorough=process.argv.includes('--audit-all')||process.argv.includes('--cover');
   const g=projectedRows(M,p,q,!thorough), missing=g.support.filter(x=>!x).length;
   if(missing||process.argv.includes('--audit-all')){
    if(rowSignature(g.rows)!==rowSignature(byZeroRows(M,p,q)))throw Error('independent row sets disagree');
   }
   if(missing){why={p,q,missing};break;}
   // Exact support already computed; only successful negative certificates
   // are eligible for a stronger claim if the optional cover was requested.
   if(process.argv.includes('--cover')){
    const d=projectedCover(g.rows,200);
    if(d.result===false){
     if(rowSignature(g.rows)!==rowSignature(byZeroRows(M,p,q)))throw Error('negative cover row sets disagree');
     why={p,q,cover:d.visits};break;
    }
   }
  }
  if(why){if(why.missing)nSupport++;else nCover++; flags.push({ordinal,physical,...why});}
  else nPass++;
 }
 if(flags.length===n)directWhole.push(canon(packet).canonical);
 console.log(JSON.stringify({packet,n,automorphism,physical:F.physical,flags}));
}
const known = new Set([...newFamilies,...old].map(P=>canon(P).canonical));
console.log(JSON.stringify({wholeExcluded:directWhole.length,knownOverlap:directWhole.filter(k=>known.has(k)).length}));
console.log(JSON.stringify({partitions:selected.length,chartCount,physicalCount,dirsChecked,nSupport,nCover,nPass}));

console.error(JSON.stringify(process.resourceUsage()));
