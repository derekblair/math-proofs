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

const oldToNew=Array(45), location=Array(45);
function planeCols(i){return [3*i,3*i+1,3*i+2,18+3*i,18+3*i+1,18+3*i+2,36+i,...(i>=3?[42+i-3]:[])];}
for(let i=0;i<6;i++)for(const [j,v] of planeCols(i).entries()){
 oldToNew[v]=i<3?7*i+j:21+8*(i-3)+j;
 location[v]=i<3?{plus:7*i+j}:j>=6?{plus:21+2*(i-3)+j-6}:{plus:27+12*(i-3)+j,minus:33+12*(i-3)+j,q:i===3?2:3,canFlip:true};
}
if(new Set(oldToNew).size!==45)throw Error('coordinate order');
const packedIndex=Array.from({length:63},(_,i)=>1n<<BigInt(i));
const starMask=(1n<<21n)-1n;
function pairKey({R,I,varCount:n}){
 if(n!==45||R.length!==38||I.length!==60||R[36][36]!==1||R[36][45]!==1||R[37][18]!==1||R[37][45]!==0||I.some(r=>r[45]))throw Error('unexpected gauge');
 return {R:R.filter((_,i)=>i!==36).map((r,i)=>wideRow(r,i===36?-1:i%4)),I:I.map((r,i)=>wideRow(r,i<24?-1:(i-24)%4))};
}
function wideRow(r,q){
 let one=0n,two=0n;
 for(let j=0;j<45;j++){
  const v=r[j];
  if(!v)continue;
  const {plus,minus,q:target,canFlip}=location[j], first=packedIndex[plus];
  if(v===1)one|=first;else two|=first;
  if(minus===undefined)continue;
  const second=packedIndex[minus], change=canFlip&&target===q;
  if((v===1)!==change)one|=second;else two|=second;
 }
 return [one,two];
}
function selectWide([a,b],s){
 const col=mask=>{
  let z=mask&starMask;
  for(let i=0;i<3;i++){
   const part=(mask>>BigInt(27+12*i+((s>>i)&1)*6))&63n;
   const fixed=(mask>>BigInt(21+2*i))&3n;
   z|=(part|(fixed<<6n))<<BigInt(21+8*i);
  }
  return z;
 };
 return [col(a),col(b)];
}
const shiftLegacy=Array.from({length:3},(_,i)=>[
 BigInt(27+12*i),BigInt(33+12*i),BigInt(21+8*i)
]);
const maskIndices=Array.from({length:8},(_,s)=>[s&1,2+((s>>1)&1),4+((s>>2)&1)]);
function indexedPacked(r){
 return r.map(mask=>({
  common:shiftLegacy.reduce((z,_,i)=>z|(((mask>>BigInt(21+2*i))&3n)<<BigInt(27+8*i)),mask&starMask),
  arms:shiftLegacy.flatMap(([a,b,sh])=>[((mask>>a)&63n)<<sh,((mask>>b)&63n)<<sh])
 }));
}
function chooseIndexed(r,s){
 const [i,j,k]=maskIndices[s];
 return r.map(({common,arms})=>common|arms[i]|arms[j]|arms[k]);
}
function sharedStars(Z){
 const {R,I}=pairKey(coeffMatrix(Z,0)), pivot=[];
 let ops=0;
 for(let j=0;j<21;j++){
  const h=packedIndex[j],t=R.findIndex((r,i)=>i>=pivot.length&&((r[0]|r[1])&h));
  if(t<0)continue;
  const at=pivot.length;
  [R[t],R[at]]=[R[at],R[t]];
  if(R[at][1]&h)R[at]=neg(R[at]);
  const row=R[at], inverse=neg(row);
  for(let i=at+1;i<R.length;i++){
   if(R[i][0]&h){R[i]=add(R[i],inverse);ops++;}
   else if(R[i][1]&h){R[i]=add(R[i],row);ops++;}
  }
  for(let i=0;i<I.length;i++){
   if(I[i][0]&h){I[i]=add(I[i],inverse);ops++;}
   else if(I[i][1]&h){I[i]=add(I[i],row);ops++;}
  }
  pivot.push(h);
 }
 const frozen=R.slice(0,pivot.length).map(indexedPacked), rest=R.slice(pivot.length).map(indexedPacked), inequalities=I.map(indexedPacked);
 function select(sign){
  const stars=frozen.map((r,i)=>({row:chooseIndexed(r,sign),pivot:pivot[i]})), residual=[];
  for(const r of rest)extend(chooseIndexed(r,sign),residual);
  const forms=inequalities.map(r=>chooseIndexed(r,sign));
  return {basis:stars.concat(residual),forms,residual,stars};
 }
 return {select,ops,rank:pivot.length};
}
function closeShared({basis,forms},width=45){
 const key=([a,b])=>(a<<BigInt(width))|b;
 const original=basis.length;
 let rounds=0;
 while(true){
  rounds++;
  const seen=new Map();
  for(const row of forms){
   const r=reduce(row,basis);
   if(iszero(r))return {dead:true,forced:basis.length-original,rounds};
   const v=normal(r);seen.set(key(v),v);
  }
  forms=[...seen.values()];
  let gains=0;
  for(const [i,a] of forms.entries())for(let j=i+1;j<forms.length;j++){
   const b=forms[j],sum=add(a,b),diff=add(a,neg(b));
   const plus=seen.has(key(normal(sum))),minus=seen.has(key(normal(diff)));
   if(plus&&minus)return {dead:true,forced:basis.length-original,rounds};
   if(plus&&extend(diff,basis))gains++;
   if(minus&&extend(sum,basis))gains++;
  }
  if(!gains)return {dead:false,forced:basis.length-original,basis,forms,rounds};
 }
}
function viewShared(closure,Z,sign,emit){
 if(closure.dead)return 0;
 const {R,I,varCount:n}=coeffMatrix(Z,sign);
 const put=closure.basis.map(({row})=>Int8Array.from({length:46},(_,i)=>{
  if(i===45)return 0;
  const j=masks45[oldToNew[i]];
  return row[0]&j?1:row[1]&j?2:0;
 }));
 put.push(R[36]);
 return affineEnumeration({R:put,I,varCount:n},false,emit).ways;
}
function verifySystem(Z,shared,sign){
 const exact=coeffMatrix(Z,sign);
 function reorder(r){
  const s=new Int8Array(45);for(let i=0;i<45;i++)s[oldToNew[i]]=r[i];return packed(s);
 }
 const base=exact.R.filter((_,i)=>i!==36).reduce((B,r)=>{extend(reorder(r),B);return B;},[]);
 const {basis,forms}=shared.select(sign);
 if(base.length!==basis.length||basis.some(({row})=>!iszero(reduce(row,base))))throw Error('different equation space');
 if(forms.some((r,i)=>!iszero(reduce(add(r,neg(reorder(exact.I[i]))),base))))throw Error('different residual form');
}



function withSharedGate({stars,residual,forms}){
 const c=closeShared({basis:residual,forms});
 if(c.dead)return c;
 return {...c,basis:stars.concat(c.basis)};
}


function partialMask(bits,fixed){
 let result=(1n<<27n)-1n;
 for(let i=0;i<3;i++){
  const branch=(bits>>i)&1, chosen=(fixed>>i)&1;
  const x=BigInt(27+12*i+6*branch);
  result|=chosen?63n<<x:4095n<<BigInt(27+12*i);
 }
 return result;
}
function partialShared(Z,order=[0]){
 const parent=prepareWideModel(Z);
 if(parent.dead)return {outs:Array(8).fill(0n),killed:8,shared:1};
 const outs=Array(8).fill(0n);let killed=0,shared=1;
 function run(source,level,mask,values){
  if(level===order.length){
   for(let s=0;s<8;s++)if((s&mask)===values){
    outs[s]=componentCount(evaluateWide(source,s)).ways;
   }
   return;
  }
  const h=1<<order[level];
  for(const v of [values,values|h]){
   const next=mask|h, select=partialMask(v,next), basis=[];
   for(const {row:[a,b]} of source.basis)extend([a&select,b&select],basis);
   const C=closeShared({basis,forms:source.forms.map(([a,b])=>[a&select,b&select])},63);
   shared++;
   if(C.dead){killed+=2**(2-level);continue;}
   run(C,level+1,next,v);
  }
 }
 run(parent,0,0,0);
 return {outs,killed,shared};
}
function prepareWideModel(Z){
 const {R,I}=pairKey(coeffMatrix(Z,0)),basis=[];
 for(const r of R)extend(r,basis);
 return closeShared({basis,forms:I},63);
}
function evaluateWide(common,s){
 if(common.dead)return common;
 const B=[];
 for(const {row} of common.basis)extend(selectWide(row,s),B);
 return closeShared({basis:B,forms:common.forms.map(r=>selectWide(r,s))});
}


const allSamples=[[fixtureMasks[0],0],...[[[29131,691764,133496832],16384],[[45938,42140813,92030976],0],[[276122,16976229,116965376],256],[[287635,3343468,130586624],2],[[288440,3342663,130586624],0],[[304339,42599212,91314176],0],[[320402,10030093,123867232],0],[[337253,101745306,32135168],0],[[792220,21129251,112296256],0],[[796444,21121187,112300096],0],[[799656,83987463,49430608],0],[[811700,84051019,49355008],0],[[815778,102796301,30605648],0],[[828308,43123787,90265632],0],[[829556,21168523,112219648],0],[[830256,42075335,91312136],0],[[895080,17974407,115348240],0],[[1843996,21055587,111318144],0],[[2627000,18031111,113559616],0],[[2634600,26264595,105318532],0],[[2638712,43033607,88545408],0],[[2643100,4622627,126952000],0],[[2644146,13697805,117875776],0],[[2659621,101001290,30556816],0],[[2672805,51839050,79705872],0],[[2892972,58886211,72438544],0],[[2902188,109122067,22193472],0],[[3679532,29411409,101126786],0]]].map(x=>x[0]);
function run(wide=false){
 const stat={charts:0,signs:0,wholeDead:0,allImpossible:0,positive:0,halfKilled:0,oldMs:0,rootMs:0,starMs:0,halfMs:0};
 for(const mask of wide?allSamples:fixtureMasks){
  const total=mask.map(x=>packets(x).length).reduce((a,b)=>a*b,1);
  const n=wide?total:Math.min(32,total);
  for(let ord=0;ord<n;ord++){
   const Z=chartStates(mask,ord);
   let t=Date.now();
   const root=partialShared(Z,[]);stat.rootMs+=Date.now()-t;
   t=Date.now();
   const old=Array.from({length:8},(_,s)=>componentCount(closeTernary(coeffMatrix(Z,s))).ways);
   stat.oldMs+=Date.now()-t;
   if(root.outs.some((x,i)=>x!==old[i]))throw Error('shared model sign count disagrees');
   if(!wide){
    t=Date.now();const S=sharedStars(Z);
    const star=Array.from({length:8},(_,s)=>componentCount(withSharedGate(S.select(s))).ways);stat.starMs+=Date.now()-t;
    t=Date.now();const half=partialShared(Z,[0]);stat.halfMs+=Date.now()-t;
    if([star,half.outs].some(a=>a.some((x,i)=>x!==old[i])))throw Error('shared optimization sign count disagrees');
    for(let sign=0;sign<8;sign++)verifySystem(Z,S,sign);
    stat.halfKilled+=half.killed;
   }
   stat.charts++;stat.signs+=8;stat.wholeDead+=root.killed===8;
   stat.allImpossible+=old.every(x=>!x);stat.positive+=old.filter(x=>x>0n).length;
  }
 }
 const expected=wide?2152:136;
 if(stat.charts!==expected)throw Error('chart tally mismatch');
 if(!wide&&(stat.wholeDead!==12||stat.allImpossible!==98||stat.positive!==183||stat.halfKilled!==312))throw Error('scoped replay tally mismatch');
 for(const [packet,chart,sign] of [[0,0,0],[2,0,0],[3,0,2],[5,0,0]]){
  const Z=chartStates(fixtureMasks[packet],chart),A=new Set(),B=new Set();
  const count=affineEnumeration(coeffMatrix(Z,sign),false,x=>{A.add(x.join(''));return false;}).ways;
  const n=viewShared(evaluateWide(prepareWideModel(Z),sign),Z,sign,x=>{B.add(x.join(''));return false;});
  if(count!==n||A.size!==count||B.size!==n||[...A].some(s=>!B.has(s)))throw Error('different normalized emitter set');
 }
 console.log(stat);
}

const fs=require('node:fs'),P=require('./project');
const lines=fs.readFileSync(process.argv[2]||'../MANIFEST.log','utf8').trim().split('\n').map(JSON.parse).filter(x=>x.i%64===32);
let comparisons=0, charts=0;
for(const r of lines){
 const Z=P.chartSetup(r.packet,-1,r.ordinal).states;
 const D=pairKey(coeffMatrix(Z,0));
 for(let s=0;s<8;s++){
  const M=coeffMatrix(Z,s);
  if(!M.R[36].every((v,j)=>v===+(j===36||j===45))||
     !M.R[37].every((v,j)=>v===+(j===18))||
     M.R.some((r,i)=>i!==36&&r[45])||
     !M.I.some(r=>r.every((v,j)=>v===+(j===36))))
    throw Error('unexpected common gauge or units');
  for(const [arr,E] of [[D.R,M.R.filter((_,i)=>i!==36)],[D.I,M.I]]){
   if(arr.length!==E.length)throw Error('bad exact row dimensions');
   for(const [i,r] of arr.entries()){
    const [one,two]=selectWide(r,s);
    if(one&two)throw Error('selected coefficient masks overlap');
    for(let j=0;j<45;j++){
     const b=1n<<BigInt(oldToNew[j]), x=one&b?1:two&b?2:0;
     if(x!==E[i][j])throw Error('wide row selector does not match independently generated legacy signed row');
     comparisons++;
    }
   }
  }
 }
 charts++;
}
console.log(JSON.stringify({charts,signs:charts*8,comparisons}));
