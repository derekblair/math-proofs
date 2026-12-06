
const assert=(b,m)=>{if(!b)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
const pc=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
const mod=(x,n)=>((x%n)+n)%n;
// Circle one-factorization; N-1 rotations, N even. Each matching is a disjoint full roster.
function factors(N){assert(N%2===0&&N>=2,'N');let out=[];for(let r=0;r<N-1;r++){let g=[[N-1,r]];for(let d=1;d<N/2;d++)g.push([mod(r+d,N-1),mod(r-d,N-1)]);out.push(g);}return out;}
function blocks(g,l,m){assert(l*m<=g.length,'fit');return range(l).map(i=>g.slice(i*m,(i+1)*m));}
function masks(g,l,m){return blocks(g,l,m).map(b=>b.map(([u,v])=>[u,v]));}
function direct(A,flags,j,ms,l,m){if(j>=ms.length)return true;let B=blocks(ms[j],l,m);for(let i=l-1;i>=0;i--)if(B[i].every(([u,v])=>A[u]===A[v]))return flags[i]===1;return true;}
function compileRobust(N,l,m,h){let ms=factors(N),q=Math.ceil(Math.sqrt(N-1)),gs=[];
 for(let s=0;s<=h;s++)for(let t=0;t<=h;t++){let j=s%q+q*(t%q);if(j>=ms.length)continue;let B=blocks(ms[j],l,m);
  for(let i=0;i<l;i++)for(let b of [0,1]){let K=1n<<BigInt(m),w=Array(N+l+2*h).fill(0n);for(let k=0;k<m;k++){let [u,v]=B[i][k],p=1n<<BigInt(k);w[u]+=p;w[v]-=p;}w[N+i]=K;for(let c=0;c<h;c++){w[N+l+c]=2n*K;w[N+l+h+c]=2n*K*BigInt(h+1);}
   let offset=K*BigInt(-b-2*s-2*(h+1)*t),weight=(1n<<BigInt(i+1))*(b?1n:-1n);gs.push({w,offset,weight,j,i,b,s,t,ms:ms.length});
  }
 }return {N,l,m,h,q,gs,ms};}
function score(C,x){let z=1n,act=0;for(let g of C.gs){let L=g.offset;for(let i=0;i<x.length;i++)if(x[i])L+=g.w[i];let a=(L>=0n?1n:0n)-(L>=1n?1n:0n);z+=g.weight*a;act+=Number(a);}return {z,act};}
function decode(C,x){let {N,l,h,q}=C,s=x.slice(N+l,N+l+h).reduce((a,b)=>a+b,0),t=x.slice(N+l+h).reduce((a,b)=>a+b,0),j=s%q+q*(t%q);return {j,A:x.slice(0,N),flags:x.slice(N,N+l),s,t};}
function output(C,x){let {j,A,flags}=decode(C,x);return direct(A,flags,j,C.ms,C.l,C.m);}
function choose(n,k){if(k<0||k>n)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r;}
function countFormula(C){let {N,l,m,h,q,ms}=C,R=Array(q).fill(0n);for(let k=0;k<=h;k++)R[k%q]+=choose(h,k);let V=0n;for(let j=0;j<ms.length;j++)V+=R[j%q]*R[Math.floor(j/q)];let all=1n<<BigInt(N+l),no=(1n<<BigInt(N+l-m*l))*((1n<<BigInt(m))-1n)**BigInt(l),valid=(all+no)/2n;return V*valid+((1n<<BigInt(2*h))-V)*all;}
function selectResidue(vals,q,target){let base=vals.reduce((a,b)=>a+(b===1?1:0),0),free=vals.filter(v=>v===-1).length,need=mod(target-base,q);if(need>free)return null;return vals.map(v=>v===-1?(need-- >0?1:0):v);}
function restriction(C,A,B,fixed,flags,control1,control2,l2,m2){
 let {N,l,m,q,ms}=C,side=Array(N).fill(-1);for(let x of A)side[x]=0;for(let x of B)side[x]=1;
 for(let j=0;j<ms.length;j++){
  let c1=selectResidue(control1,q,j%q),c2=selectResidue(control2,q,Math.floor(j/q));if(!c1||!c2)continue;
  let bs=blocks(ms[j],l,m),good=[];
  if(bs.some(b=>b.every(([u,v])=>fixed[u]!==-1&&fixed[v]!==-1&&fixed[u]===fixed[v])))continue; // cannot deactivate a wholly fixed equal block
  for(let i=0;i<l;i++){if(flags[i]!==-1||bs[i].some(([u,v])=>fixed[u]!==-1&&fixed[v]!==-1&&fixed[u]!==fixed[v]))continue;
   let cross=bs[i].filter(([u,v])=>fixed[u]===-1&&fixed[v]===-1&&side[u]!==-1&&side[v]!==-1&&side[u]!==side[v]);if(cross.length>=m2)good.push({i,cross:cross.slice(0,m2)});
  }
  if(good.length<l2)continue;
  let data=fixed.slice(),F=flags.slice(),selected=good.slice(0,l2),idx=new Map(selected.map((z,k)=>[z.i,{...z,k}]));let freePairs=[];
  for(let i=0;i<l;i++){let B=bs[i],z=idx.get(i);if(z){F[i]=z.k%2===0?0:1;for(let [u,v]of B){if(z.cross.some(([a,b])=>a===u&&b===v)){freePairs.push(side[u]===0?[u,v]:[v,u]);continue;}if(data[u]===-1&&data[v]===-1){data[u]=data[v]=0;}else if(data[u]===-1)data[u]=data[v];else if(data[v]===-1)data[v]=data[u];else assert(data[u]===data[v],'selected mismatched');}}
   else{let bad=B.some(([u,v])=>data[u]>=0&&data[v]>=0&&data[u]!==data[v]);if(!bad){let p=B.find(([u,v])=>data[u]===-1||data[v]===-1);assert(p,'deactivate');let [u,v]=p;if(data[u]===-1&&data[v]===-1){data[u]=0;data[v]=1;}else if(data[u]===-1)data[u]=1-data[v];else data[v]=1-data[u];}for(let [u,v]of B){if(data[u]===-1)data[u]=0;if(data[v]===-1)data[v]=0;}}
  }
  let use=new Set(freePairs.flat());for(let i=0;i<N;i++)if(data[i]===-1&&!use.has(i))data[i]=0;for(let i=0;i<l;i++)if(F[i]===-1)F[i]=0;
  return {j,data,F,c1,c2,freePairs,selected:selected.map(z=>z.i)};
 }
 return null;
}
function subInput(R,l2,m2,x,y){let d=R.data.slice();R.freePairs.forEach(([u,v],i)=>{d[u]=x[i];d[v]=y[i];});return d.concat(R.F,R.c1,R.c2);}
function seedValue(x,y,l,m){for(let i=l-1;i>=0;i--){if(range(m).every(k=>x[i*m+k]===y[i*m+k]))return i%2===1;}return true;}

function randomGroupFactors(N,seed){let r=seed;const rand=()=>((r=Math.imul(1664525,r)+1013904223|0)>>>0)/2**32;let G=factors(N);for(let g of G)for(let i=g.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[g[i],g[j]]=[g[j],g[i]];}return G;}
function compileParity(N,l,m,h,h0,ms){let q=Math.ceil(Math.sqrt(ms.length)),gs=[],n=N+l*h0+2*h;
 for(let s=0;s<=h;s++)for(let t=0;t<=h;t++){let j=s%q+q*(t%q);if(j>=ms.length)continue;let B=blocks(ms[j],l,m);
  for(let i=0;i<l;i++)for(let z=0;z<=h0;z++){let K=1n<<BigInt(m),P=BigInt(h0+1),w=Array(n).fill(0n);for(let k=0;k<m;k++){let [u,v]=B[i][k],p=1n<<BigInt(k);w[u]+=p;w[v]-=p;}for(let c=0;c<h0;c++)w[N+i*h0+c]=K;for(let c=0;c<h;c++){w[N+l*h0+c]=K*P;w[N+l*h0+h+c]=K*P*BigInt(h+1);}
   let offset=-K*(BigInt(z)+P*(BigInt(s)+BigInt(h+1)*BigInt(t))),weight=(1n<<BigInt(i+1))*(z%2?1n:-1n);gs.push({w,offset,weight,j,i,z,s,t});
  }
 }return {N,l,m,h,h0,q,gs,ms};}
function parityDecode(C,x){let {N,l,h,h0,q}=C,s=x.slice(N+l*h0,N+l*h0+h).reduce((a,b)=>a+b,0),t=x.slice(N+l*h0+h).reduce((a,b)=>a+b,0),j=s%q+q*(t%q),flags=range(l).map(i=>x.slice(N+i*h0,N+(i+1)*h0).reduce((a,b)=>a+b,0)%2);return {j,A:x.slice(0,N),flags};}
function parityOutput(C,x){let {j,A,flags}=parityDecode(C,x);return direct(A,flags,j,C.ms,C.l,C.m);}
function parityRestriction(C,A,B,fixed,flagGroups,c1,c2,l2,m2){
 let flags=flagGroups.map(g=>g.includes(-1)?-1:g.reduce((a,b)=>a+b,0)%2),R=restriction(C,A,B,fixed,flags,c1,c2,l2,m2);if(!R)return null;
 let f=[];for(let i=0;i<C.l;i++){let g=flagGroups[i],t=selectResidue(g,2,R.F[i]);assert(t,'flag');f.push(...t);}return {...R,F:f};
}
function parityCount(C){let {N,l,m,h,h0,q,ms}=C,R=Array(q).fill(0n);for(let k=0;k<=h;k++)R[k%q]+=choose(h,k);let V=0n;for(let j=0;j<ms.length;j++)V+=R[j%q]*R[Math.floor(j/q)];let all=1n<<BigInt(N+l*h0),no=(1n<<BigInt(N+l*h0-m*l))*((1n<<BigInt(m))-1n)**BigInt(l),valid=(all+no)/2n;return V*valid+((1n<<BigInt(2*h))-V)*all;}

function auditOrdinary(){
let roster=0;for(let N of [2,4,6,8,10,16,24,50,128]){let G=factors(N),seen=new Set();for(let g of G){assert(new Set(g.flat()).size===N,'roster');for(let [u,v]of g){let k=Math.min(u,v)+','+Math.max(u,v);assert(!seen.has(k),'dup');seen.add(k);roster++;}}assert(seen.size===N*(N-1)/2,'complete');}
let assignments=0,gateEvals=0,counts=[];
for(let [N,l,m,h]of [[4,2,1,2],[6,2,1,3],[8,2,2,3]]){let C=compileRobust(N,l,m,h),n=N+l+2*h,ct=0n,all=1<<n;
 for(let a=0;a<all;a++){let x=range(n).map(i=>(a>>i)&1),R=score(C,x),v=output(C,x);assert((R.z>0n)===v&&R.z!==0n,'compiled sign');if(v)ct++;assignments++;gateEvals+=C.gs.length;}
 assert(ct===countFormula(C),'count');counts.push({N,n,ct:String(ct),equalities:C.gs.length});
}
let cutCases=0,embedded=0,restrictions=0,restrictOutputs=0,seed=93481;const rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32;
for(let [N,l,m,h,l2,m2]of [[8,2,2,4,1,1],[12,3,2,5,2,1],[16,4,2,6,2,1],[24,4,3,7,2,1],[32,4,4,9,2,2],[64,8,4,12,3,2]]){
 let C=compileRobust(N,l,m,h),splits=N<=12?range(1<<N).filter(x=>pc(x)===N/2).map(x=>range(N).filter(i=>x>>i&1)):range(500).map(()=>range(N).sort(()=>rnd()-.5).slice(0,N/2));
 for(let A of splits){let aset=new Set(A),B=range(N).filter(i=>!aset.has(i)),f=Array(N).fill(-1),flags=Array(l).fill(-1),c1=Array(h).fill(-1),c2=Array(h).fill(-1),R=restriction(C,A,B,f,flags,c1,c2,l2,m2);cutCases++;if(!R)continue;embedded++;
 for(let r=0;r<5;r++){let xx=range(l2*m2).map(()=>rnd()<.5?0:1),yy=range(l2*m2).map(()=>rnd()<.5?0:1),z=subInput(R,l2,m2,xx,yy);assert(output(C,z)===seedValue(xx,yy,l2,m2),'restriction');restrictOutputs++;}
 let fixed=[A[0],B[0]];for(let j of fixed)f[j]=rnd()<.5?0:1;let aa=A.filter(i=>f[i]===-1),bb=B.filter(i=>f[i]===-1);if(h-C.q>=1)c1[0]=1;
 R=restriction(C,aa,bb,f,flags,c1,c2,l2,m2);if(R){restrictions++;for(let r=0;r<5;r++){let xx=range(l2*m2).map(()=>rnd()<.5?0:1),yy=range(l2*m2).map(()=>rnd()<.5?0:1),z=subInput(R,l2,m2,xx,yy);assert(fixed.every(i=>z[i]===f[i]),'fixed');assert(output(C,z)===seedValue(xx,yy,l2,m2),'partial restriction');restrictOutputs++;}}
 }
}
return {roster,assignments,gateEvals,counts,cutCases,embedded,restrictions,restrictOutputs};
}
function auditParity(){
let count=0n,assignments=0,gates=0,cutTests=0,embed=0,outputs=0,seed=6741;const rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32;
let C=compileParity(4,2,1,2,2,randomGroupFactors(4,917));for(let z=0;z<(1<<(C.N+C.l*C.h0+2*C.h));z++){let x=range(C.N+C.l*C.h0+2*C.h).map(i=>z>>i&1),v=parityOutput(C,x),s=score(C,x);assert((s.z>0n)===v&&s.z!==0n,'parity compiler');if(v)count++;assignments++;gates+=C.gs.length;}assert(count===parityCount(C),'parity count');
for(let [N,l,m,h,h0,l2,m2]of [[16,4,2,8,2,2,1],[24,4,3,10,3,2,1],[48,6,4,12,4,2,2],[64,8,4,14,4,3,2]]){let C=compileParity(N,l,m,h,h0,randomGroupFactors(N,seed));
 for(let r=0;r<200;r++){let A=range(N).sort(()=>rnd()-.5).slice(0,N/2),S=new Set(A),B=range(N).filter(x=>!S.has(x)),f=Array(N).fill(-1),fg=range(l).map(()=>Array(h0).fill(-1)),c1=Array(h).fill(-1),c2=Array(h).fill(-1);
  for(let u of A.slice(0,2).concat(B.slice(0,2)))f[u]=rnd()<.5?0:1;for(let g of fg)g[0]=1;for(let i=0;i<Math.min(3,h-C.q);i++)c1[i]=i%2;
  let R=parityRestriction(C,A.filter(i=>f[i]===-1),B.filter(i=>f[i]===-1),f,fg,c1,c2,l2,m2);cutTests++;if(!R)continue;embed++;
  for(let t=0;t<10;t++){let u=range(l2*m2).map(()=>rnd()<.5?0:1),v=range(l2*m2).map(()=>rnd()<.5?0:1),x=subInput(R,l2,m2,u,v);assert(parityOutput(C,x)===seedValue(u,v,l2,m2),'parity embedding');for(let i=0;i<N;i++)if(f[i]!==-1)assert(x[i]===f[i],'fixed data');for(let i=0;i<l;i++)assert(x[N+i*h0]===1,'fixed flags');outputs++;}
 }
}
return {count:String(count),assignments,gates,cutTests,embed,outputs};
}
console.log(JSON.stringify({ordinary:auditOrdinary(),parity:auditParity()},null,2));
