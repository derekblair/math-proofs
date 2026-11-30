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

function chartStates(masks,ordinal=0){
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

 return states;
}


const masks45=Array.from({length:46},(_,i)=>1n<<BigInt(i));
function packed(r){
 let pos=0n, neg=0n;
 for(const [i,v] of r.entries())if(v===1)pos|=masks45[i];else if(v===2)neg|=masks45[i];
 return [pos,neg];
}
function add(A,B){
 const [a,b]=A,[c,d]=B;
 const ma=~(a|b),mb=~(c|d);
 return [(a&mb)|(c&ma)|(b&d),(b&mb)|(d&ma)|(a&c)];
}
const iszero=([a,b])=>!(a|b);
const neg=([a,b])=>[b,a];
function lead([a,b]){const x=a|b;return x&-x;}
const normal=(r,p=lead(r))=>r[0]&p?r:neg(r);
const keyForm=([a,b])=>(a<<45n)|b;
function reduce(row,basis){
 for(const {row:r,pivot} of basis){
  if(row[0]&pivot)row=add(row,neg(r));
  else if(row[1]&pivot)row=add(row,r);
 }
 return row;
}
function extend(row,basis){
 const r=reduce(row,basis);
 if(iszero(r))return false;
 const pivot=lead(r);
 const at=basis.findIndex(x=>x.pivot>pivot);
 const node={row:normal(r,pivot),pivot};
 if(at<0)basis.push(node);else basis.splice(at,0,node);
 return true;
}
function closeTernary({R,I,varCount}){
 if(varCount!==45||R.at(-2)[36]!==1||R.at(-2)[45]!==1||R.at(-1)[18]!==1||R.at(-1)[45]!==0||I.some(r=>r[45]))throw Error('unexpected gauge');
 const basis=[];
 for(let i=0;i<R.length;i++)if(i!==R.length-2)extend(packed(R[i]),basis);
 const original=basis.length;
 let forms=I.map(packed),rounds=0, bulk=0;
 while(true){
  rounds++;
  const seen=new Map();
  for(const row of forms){
   const reduced=reduce(row,basis);
   if(iszero(reduced))return {dead:true,rounds,forced:basis.length-original,bulk};
   const canonical=normal(reduced);
   seen.set(keyForm(canonical),canonical);
  }
  forms=[...seen.values()];
  let extra=0;
  for(const [i,a] of forms.entries())for(let j=i+1;j<forms.length;j++){
   const b=forms[j], sum=add(a,b), diff=add(a,neg(b));
   const needSum=seen.has(keyForm(normal(sum))), needDiff=seen.has(keyForm(normal(diff)));
   if(needSum&&needDiff)return {dead:true,rounds,forced:basis.length-original,bulk,fullLine:true};
   if(needSum&&extend(diff,basis))extra++;
   if(needDiff&&extend(sum,basis))extra++;
  }
  bulk+=extra;
  if(!extra)return {dead:false,rounds,forced:basis.length-original,bulk,basis,forms};
 }
}
function literalFormCount(base,cl,emit=null){
 if(cl.dead)return 0;
 const {R,I,varCount:n}=base;
 const put=cl.basis.map(({row})=>{
  const v=Int8Array.from({length:n+1},(_,i)=>row[0]&masks45[i]?1:row[1]&masks45[i]?2:0);
  return v;
 });
 put.push(R.at(-2));
 return affineEnumeration({R:put,I,varCount:n},false,emit).ways;
}


function componentCount(closure){
 if(closure.dead)return {ways:0n,nodes:0};
 const pivots=[], dependent=[];
 let dimension=0;
 for(const form of closure.forms){
  let reduced=form, expansion=[0n,0n];
  for(const {row,pivot,rep} of pivots){
   if(reduced[0]&pivot){reduced=add(reduced,neg(row));expansion=add(expansion,rep);}
   else if(reduced[1]&pivot){reduced=add(reduced,row);expansion=add(expansion,neg(rep));}
  }
  if(iszero(reduced)){dependent.push(expansion);continue;}
  const pivot=lead(reduced);
  let rep=add([masks45[dimension++],0n],neg(expansion));
  if(reduced[1]&pivot){rep=neg(rep);reduced=neg(reduced);}
  const i=pivots.findIndex(x=>x.pivot>pivot);
  const e={row:reduced,pivot,rep};
  if(i<0)pivots.push(e);else pivots.splice(i,0,e);
 }
 const groups=Array.from({length:dimension},(_,i)=>i);
 const cols=dependent.map(F=>groups.flatMap((_,i)=>F[0]&masks45[i]?[[i,1]]:F[1]&masks45[i]?[[i,2]]:[]));
 for(const a of cols){
  const target=groups[a[0][0]];
  for(const [i] of a){const old=groups[i];for(let j=0;j<groups.length;j++)if(groups[j]===old)groups[j]=target;}
 }
 const components=[...new Set(groups)].map(g=>{const X=groups.flatMap((u,i)=>u===g?[i]:[]);
  const R=cols.filter(a=>groups[a[0][0]]===g);
  return {X,R};
 });
 let ways=1n,nodes=0;
 const val=new Int8Array(dimension);
 for(const {X,R} of components){
  if(!R.length){ways*=2n**BigInt(X.length);continue;}
  const order=X.slice().sort((a,b)=>R.filter(x=>x.some(t=>t[0]===b)).length-R.filter(x=>x.some(t=>t[0]===a)).length);
  const check=order.map((_,i)=>R.filter(a=>Math.max(...a.map(([j])=>order.indexOf(j)))===i));
  let local=0;
  function search(i){
   nodes++;
   if(i===order.length){local++;return;}
   for(const x of [1,2]){
    val[order[i]]=x;
    if(check[i].every(a=>a.reduce((n,[j,c])=>n+val[j]*c,0)%3))search(i+1);
   }
  }
  search(0);
  ways*=BigInt(local);
  if(!ways)break;
 }
 const free=45-closure.basis.length-dimension;
 return {ways:ways*3n**BigInt(free)/2n,dimension,free,nodes,componentSizes:components.map(c=>c.X.length),forms:closure.forms.length};
}


const fixtureMasks=[
 [29131,117178372,17010224],[29131,691764,133496832],[276122,16976229,116965376],[287635,3343468,130586624],
 [45938,42140813,92030976],[22070433,69802250,42345044],[3679532,29411409,101126786]
];
function syntheticCap(){
 const F=[[1,0,1,1],[1,0,1,2],[1,1,2,1],[1,0,2,0],[1,2,1,0],[1,2,2,1],[1,1,0,2],[0,0,1,0],[1,2,1,2],[1,1,2,0]];
 for(let k=0;k<81;k++){
  const x=Array.from({length:4},(_,i)=>Math.floor(k/3**i)%3);
  if(F.every(a=>a.reduce((s,v,i)=>s+v*x[i],0)%3))throw Error('cap is not empty');
 }
 const make=(i,v)=>{const X=new Int8Array(46);X[i]=1;X[45]=v;return X;};
 const I=F.map(a=>{const X=new Int8Array(46);X.set(a);return X;});
 I.push(make(36,0));
 const cl=closeTernary({R:[make(36,1),make(18,0)],I,varCount:45});
 if(cl.dead||cl.forced||componentCount(cl).ways!==0n)throw Error('missing independent fallback');
}
function walk(mask,n,visit){
 for(let k=0;k<n;k++){
  const Z=chartStates(mask,k);
  for(let sign=0;sign<8;sign++)visit(Z,sign);
 }
}
function run(wide=false){
 syntheticCap();
 let charts=0,dead=0,positive=0,emptyAfter=0,nontrivial=0,nodes=0,baseline=0;
 const families=wide?[[fixtureMasks[0],0],...[[[29131,691764,133496832],16384],[[45938,42140813,92030976],0],[[276122,16976229,116965376],256],[[287635,3343468,130586624],2],[[288440,3342663,130586624],0],[[304339,42599212,91314176],0],[[320402,10030093,123867232],0],[[337253,101745306,32135168],0],[[792220,21129251,112296256],0],[[796444,21121187,112300096],0],[[799656,83987463,49430608],0],[[811700,84051019,49355008],0],[[815778,102796301,30605648],0],[[828308,43123787,90265632],0],[[829556,21168523,112219648],0],[[830256,42075335,91312136],0],[[895080,17974407,115348240],0],[[1843996,21055587,111318144],0],[[2627000,18031111,113559616],0],[[2634600,26264595,105318532],0],[[2638712,43033607,88545408],0],[[2643100,4622627,126952000],0],[[2644146,13697805,117875776],0],[[2659621,101001290,30556816],0],[[2672805,51839050,79705872],0],[[2892972,58886211,72438544],0],[[2902188,109122067,22193472],0],[[3679532,29411409,101126786],0]]].map(x=>x[0]):fixtureMasks;
 for(const mask of families){
  const total=mask.map(x=>packets(x).length).reduce((x,y)=>x*y,1);
  const n=wide?total:Math.min(total,32);
  charts+=n;
  walk(mask,n,(Z,sign)=>{
   const C=closeTernary(coeffMatrix(Z,sign)), B=componentCount(C);
   if(!wide){
    const A=affineEnumeration(coeffMatrix(Z,sign));
    if(BigInt(A.ways)!==B.ways)throw Error('old and new count differ');
    baseline+=A.nodes;
   }
   dead+=Number(C.dead);
   positive+=Number(B.ways>0n);
   emptyAfter+=Number(!C.dead&&B.ways===0n);
   nontrivial+=Number(!C.dead&&B.forms!==B.dimension);
   nodes+=B.nodes;
  });
 }
 const expected=wide?2152:136;
 if(charts!==expected)throw Error('wrong chart count');
 console.log({charts,signs:charts*8,dead,positive,emptyAfter,nontrivial,nodes,baseline});
 const selected=[[0,0,0],[2,0,0],[3,0,2],[5,0,0]];
 for(const [packet,chart,sign] of selected){
  const Z=chartStates(fixtureMasks[packet],chart),old=new Set(),next=new Set();
  const A=affineEnumeration(coeffMatrix(Z,sign),false,x=>{old.add(x.join(''));return false;});
  const R=coeffMatrix(Z,sign),B=literalFormCount(R,closeTernary(R),x=>{next.add(x.join(''));return false;});
  if(A.ways!==B||old.size!==A.ways||next.size!==B||[...old].some(x=>!next.has(x)))throw Error('emitted assignments differ');
 }
}

run(process.argv.includes('--wide'));
