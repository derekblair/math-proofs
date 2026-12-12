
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

function groupBlocks(ms,l,w,g){return range(l).map(i=>range(w).map(j=>ms.slice((i*w+j)*g,(i*w+j+1)*g)))}
function balancedOutput(C,x){let {j,A,flags}=parityDecode(C,x);if(j>=C.ms.length)return true;
 let B=groupBlocks(C.ms[j],C.l,C.w,C.g);
 for(let i=C.l-1;i>=0;i--)if(B[i].every(G=>G.reduce((s,[u,v])=>s+A[u]-A[v],0)===0))return flags[i]===1;return true;}
function compileRedundant(N,l,w,g,h,h0,ms){let q=Math.ceil(Math.sqrt(ms.length)),gs=[],n=N+l*h0+2*h;
 for(let s=0;s<=h;s++)for(let t=0;t<=h;t++){let j=s%q+q*(t%q);if(j>=ms.length)continue;let B=groupBlocks(ms[j],l,w,g),base=BigInt(g+1),K=base**BigInt(w);
  for(let i=0;i<l;i++)for(let z=0;z<=h0;z++){let P=BigInt(h0+1),weights=Array(n).fill(0n);
   for(let k=0;k<w;k++){let p=base**BigInt(k);for(let [u,v]of B[i][k]){weights[u]+=p;weights[v]-=p;}}
   for(let c=0;c<h0;c++)weights[N+i*h0+c]=K;for(let c=0;c<h;c++){weights[N+l*h0+c]=K*P;weights[N+l*h0+h+c]=K*P*BigInt(h+1);}
   let offset=-K*(BigInt(z)+P*(BigInt(s)+BigInt(h+1)*BigInt(t))),weight=(1n<<BigInt(i+1))*(z%2?1n:-1n);gs.push({w:weights,offset,weight,j,i,z,s,t});
  }
 }return {N,l,w,g,h,h0,q,gs,ms};}
function redundantCount(C){let {N,l,w,g,h,h0,q,ms}=C,R=Array(q).fill(0n);for(let k=0;k<=h;k++)R[k%q]+=choose(h,k);let V=0n;for(let j=0;j<ms.length;j++)V+=R[j%q]*R[Math.floor(j/q)];let f=l*h0,all=1n<<BigInt(N+f),block=(1n<<BigInt(2*g*w))-choose(2*g,g)**BigInt(w),no=(1n<<BigInt(N+f-2*g*w*l))*block**BigInt(l),valid=(all+no)/2n;return V*valid+((1n<<BigInt(2*h))-V)*all;}
function redundantRestriction(C,A,B,fixed,fg,c1,c2,k,t){
 let {N,l,w,g,h0,q,ms}=C,side=Array(N).fill(-1);for(let u of A)side[u]=0;for(let u of B)side[u]=1;
 for(let j=0;j<ms.length;j++){
  let s1=selectResidue(c1,q,j%q),s2=selectResidue(c2,q,Math.floor(j/q));if(!s1||!s2)continue;
  let b=groupBlocks(ms[j],l,w,g),G=[],feasible=true;
  for(let i=0;i<l;i++)for(let d=0;d<w;d++){let P=b[i][d],ff=P.filter(([u,v])=>fixed[u]===-1&&fixed[v]===-1),mis=P.reduce((s,[u,v])=>s+(fixed[u]!==-1&&fixed[v]!==-1?fixed[u]-fixed[v]:0),0);
   // unconditional cancellation, plus one spare pair for kept crossing coordinate or deactivation
   if(ff.length<=Math.abs(mis)){feasible=false;break;}}
  if(!feasible)continue;
  for(let i=0;i<l;i++)if(fg[i].includes(-1)){let cross=[];for(let d=0;d<w;d++){let p=b[i][d].find(([u,v])=>fixed[u]===-1&&fixed[v]===-1&&side[u]!==-1&&side[v]!==-1&&side[u]!==side[v]);if(p)cross.push({d,p});}if(cross.length>=t)G.push({i,cross:cross.slice(0,t)});}
  if(G.length<k)continue;
  let selected=G.slice(0,k),IX=new Map(selected.map((z,i)=>[z.i,{r:i,cs:new Map(z.cross.map(x=>[x.d,x.p]))}])),data=fixed.slice(),flags=[],freePairs=[];
  for(let i=0;i<l;i++){let z=IX.get(i),flag=z?z.r%2:0,fs=selectResidue(fg[i],2,flag);if(!fs)fs=fg[i].slice();flags.push(...fs);
   for(let d=0;d<w;d++){
    let selectedPair=z?.cs.get(d),free=[],delta=0;for(let [u,v] of b[i][d]){
     if(selectedPair&&u===selectedPair[0]&&v===selectedPair[1]){freePairs.push(side[u]===0?[u,v]:[v,u]);continue;}
     if(data[u]===-1&&data[v]===-1)free.push([u,v]);else if(data[u]===-1)data[u]=data[v];else if(data[v]===-1)data[v]=data[u];else delta+=data[u]-data[v];
    }
    // Selected block: all non-free digit contributions zero. Unselected block: first digit nonzero, preserving fixed variables.
    let need=-delta;if(!z&&d===0){let plus=1-delta,minus=-1-delta;need=Math.abs(plus)<=Math.abs(minus)?plus:minus;}
    assert(Math.abs(need)<=free.length,'group cancellation');for(let [u,v]of free){if(need>0){data[u]=1;data[v]=0;need--;}else if(need<0){data[u]=0;data[v]=1;need++;}else{data[u]=0;data[v]=0;}}assert(need===0,'cancelled');
   }
  }
  let skip=new Set(freePairs.flat());for(let i=0;i<N;i++)if(data[i]===-1&&!skip.has(i))data[i]=0;
  assert(freePairs.length===k*t,'pair roster');return {j,data,F:flags,c1:s1,c2:s2,freePairs,selected:selected.map(z=>z.i)};
 }
 return null;
}

const sumMod=(x,M)=>((x%M)+M)%M;
function modularOutput(C,x){let {j,A,flags}=parityDecode(C,x);if(j>=C.ms.length)return true;let B=blocks(C.ms[j],C.l,C.m);
 for(let i=C.l-1;i>=0;i--){let v=B[i].reduce((s,[u,v],k)=>s+C.bank[k]*(A[u]-A[v]),0);if(sumMod(v,C.M)===0)return flags[i]===1;}return true;}
function compileModular(N,l,w,bank,h,h0,ms){let m=bank.length,M=2**w,q=Math.ceil(Math.sqrt(ms.length)),gs=[],n=N+l*h0+2*h;
 for(let s=0;s<=h;s++)for(let t=0;t<=h;t++){let j=s%q+q*(t%q);if(j>=ms.length)continue;let B=blocks(ms[j],l,m),K=BigInt(2*m*M+1);
  for(let i=0;i<l;i++)for(let z=0;z<=h0;z++)for(let v=-m;v<=m;v++){let P=BigInt(h0+1),weights=Array(n).fill(0n);for(let k=0;k<m;k++){let [u,v]=B[i][k],p=BigInt(bank[k]);weights[u]+=p;weights[v]-=p;}
   for(let c=0;c<h0;c++)weights[N+i*h0+c]=K;for(let c=0;c<h;c++){weights[N+l*h0+c]=K*P;weights[N+l*h0+h+c]=K*P*BigInt(h+1);}
   let offset=-BigInt(v*M)-K*(BigInt(z)+P*(BigInt(s)+BigInt(h+1)*BigInt(t))),weight=(1n<<BigInt(i+1))*(z%2?1n:-1n);
   gs.push({w:weights,offset,weight,j,i,z,s,t,v});
  }
 }return {N,l,w,m,M,bank,h,h0,q,gs,ms};}
function modularCount(C){let {N,l,w,m,M,h,h0,q,ms}=C,R=Array(q).fill(0n);for(let k=0;k<=h;k++)R[k%q]+=choose(h,k);let V=0n;for(let j=0;j<ms.length;j++)V+=R[j%q]*R[Math.floor(j/q)];let f=l*h0,all=1n<<BigInt(N+f),block=(1n<<BigInt(2*m))-(1n<<BigInt(2*m-w)),no=(1n<<BigInt(N+f-2*m*l))*block**BigInt(l),valid=(all+no)/2n;return V*valid+((1n<<BigInt(2*h))-V)*all;}
function reachSubset(weights,M,target){let mask=(1n<<BigInt(M))-1n,p=[1n];for(let a of weights){let x=p.at(-1),s=BigInt(sumMod(a,M));p.push(x|((x<<s)&mask)|(x>>BigInt(M-Number(s))));}
 target=sumMod(target,M);if(!(p.at(-1)>>BigInt(target)&1n))return null;let out=[];for(let i=weights.length-1;i>=0;i--){if(p[i]>>BigInt(target)&1n){out.push(0);continue;}out.push(1);target=sumMod(target-weights[i],M);assert(p[i]>>BigInt(target)&1n,'subset backtrack');}assert(target===0,'target');return out.reverse();}
function allReach(weights,M){let mask=(1n<<BigInt(M))-1n,x=1n;for(let a of weights){let s=BigInt(sumMod(a,M));x=x|((x<<s)&mask)|(x>>BigInt(M-Number(s)));if(x===mask)return true;}return x===mask;}
function dissociated(ws,M){let n=ws.length;function rec(i,s,any){if(i===n)return !any||sumMod(s,M)!==0;return rec(i+1,s,any)&&rec(i+1,s+ws[i],true)&&rec(i+1,s-ws[i],true);}return rec(0,0,false);}
function modularRestriction(C,A,B,fixed,fg,c1,c2,k,t){
 let {N,l,m,M,bank,h0,q,ms}=C,side=Array(N).fill(-1);for(let u of A)side[u]=0;for(let u of B)side[u]=1;
 for(let j=0;j<ms.length;j++){let s1=selectResidue(c1,q,j%q),s2=selectResidue(c2,q,Math.floor(j/q));if(!s1||!s2)continue;
  let bs=blocks(ms[j],l,m),good=[];
  for(let i=0;i<l;i++)if(fg[i].includes(-1)){let cross=bs[i].map(([u,v],k)=>({u,v,k})).filter(({u,v})=>fixed[u]===-1&&fixed[v]===-1&&side[u]!==-1&&side[v]!==-1&&side[u]!==side[v]);if(cross.length>=t){let cs=cross.slice(0,t);if(dissociated(cs.map(z=>bank[z.k]),M))good.push({i,cs});}}
  if(good.length<k)continue;let chosen=good.slice(0,k),IX=new Map(chosen.map((z,r)=>[z.i,{r,ks:new Set(z.cs.map(y=>y.k))}])),data=fixed.slice(),flags=[],freePairs=[],valid=true;
  for(let i=0;i<l;i++){let z=IX.get(i),flag=z?z.r%2:0,fs=selectResidue(fg[i],2,flag);if(!fs)fs=fg[i].slice();flags.push(...fs);let free=[],delta=0;
    bs[i].forEach(([u,v],p)=>{if(z?.ks.has(p)){freePairs.push(side[u]===0?[u,v]:[v,u]);return;}if(data[u]===-1&&data[v]===-1)free.push({u,v,w:bank[p]});else if(data[u]===-1)data[u]=data[v];else if(data[v]===-1)data[v]=data[u];else delta+=bank[p]*(data[u]-data[v]);});
    let target=(z?0:1)-delta,reps=reachSubset(free.map(x=>x.w),M,target);if(!reps){valid=false;break;}free.forEach(({u,v},k)=>{data[u]=reps[k];data[v]=0;});
  }
  if(!valid)continue;let keep=new Set(freePairs.flat());for(let i=0;i<N;i++)if(data[i]===-1&&!keep.has(i))data[i]=0;
  assert(freePairs.length===k*t,'free pair roster');return {j,data,F:flags,c1:s1,c2:s2,freePairs,selected:chosen.map(z=>z.i)};
 }return null;
}
function distinctBank(w,C,seed){let M=2**w,bank=range(w).map(i=>2**i),seen=new Set(bank.flatMap(x=>[x,sumMod(-x,M)]));let r=seed,rand=()=>((r=Math.imul(1664525,r)+1013904223|0)>>>0)/2**32;
 while(bank.length<(C+1)*w){let x=1+Math.floor(rand()*(M-1));if(!seen.has(x)){bank.push(x);seen.add(x);seen.add(sumMod(-x,M));}}return bank;}

function groupedAudit(){
let assignments=0,gates=0,C=compileRedundant(8,2,1,2,3,1,randomGroupFactors(8,8121)),n=C.N+C.l*C.h0+2*C.h,ct=0n;
for(let z=0;z<(1<<n);z++){let x=range(n).map(i=>z>>i&1),v=balancedOutput(C,x),s=score(C,x);assert((s.z>0n)===v&&s.z!==0n,'redundant compiler');if(v)ct++;assignments++;gates+=C.gs.length;}assert(ct===redundantCount(C),'redundant count');
let cutTests=0,embed=0,outputs=0,cancelChecks=0,seed=44198;const rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32;
for(let [N,l,w,g,h,h0,k,t]of [[32,2,2,4,8,3,1,1],[64,4,2,4,12,4,2,1],[96,4,3,4,14,4,2,2],[128,4,4,4,16,4,2,2],[256,4,4,8,20,6,2,2]]){
 let C=compileRedundant(N,l,w,g,h,h0,randomGroupFactors(N,seed));for(let r=0;r<150;r++){let A=range(N).sort(()=>rnd()-.5).slice(0,N/2),S=new Set(A),B=range(N).filter(x=>!S.has(x)),f=Array(N).fill(-1),fg=range(l).map(()=>Array(h0).fill(-1)),c1=Array(h).fill(-1),c2=Array(h).fill(-1);
 for(let u of A.slice(0,Math.floor(N/12)).concat(B.slice(0,Math.floor(N/12))))f[u]=rnd()<.5?0:1;for(let F of fg)F[0]=1;for(let i=0;i<Math.min(3,h-C.q);i++)c1[i]=i%2;
 let R=redundantRestriction(C,A.filter(i=>f[i]===-1),B.filter(i=>f[i]===-1),f,fg,c1,c2,k,t);cutTests++;if(!R)continue;embed++;
 for(let v=0;v<10;v++){let X=range(k*t).map(()=>rnd()<.5?0:1),Y=range(k*t).map(()=>rnd()<.5?0:1),x=subInput(R,k,t,X,Y);assert(balancedOutput(C,x)===seedValue(X,Y,k,t),'redundant embedding');for(let i=0;i<N;i++)if(f[i]!==-1)assert(x[i]===f[i],'data fixed');for(let i=0;i<l;i++)assert(x[N+i*h0]===1,'flag fixed');outputs++;}
 }
}
return {assignments,gates,count:String(ct),cutTests,embed,outputs};
}
function modularAudit(){
let assignments=0,gates=0,C=compileModular(8,2,2,[1,2],2,1,randomGroupFactors(8,812)),n=C.N+C.l*C.h0+2*C.h,ct=0n;
for(let z=0;z<(1<<n);z++){let x=range(n).map(i=>z>>i&1),v=modularOutput(C,x),s=score(C,x);assert((s.z>0n)===v&&s.z!==0n,'modular compiler');if(v)ct++;assignments++;gates+=C.gs.length;}assert(ct===modularCount(C),'modular count');
let seed=983141,rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32,bank=distinctBank(12,16,88661),M=4096,dissChecks=0,coverChecks=0;
for(let i=0;i<bank.length;i++){assert(dissociated([bank[i]],M),'singleton');for(let j=i+1;j<bank.length;j++){assert(dissociated([bank[i],bank[j]],M),'pair');dissChecks++;}}
for(let i=0;i<1000;i++){let subset=bank.slice(12).sort(()=>rnd()-.5).slice(0,168);assert(allReach(subset,M),'sampled cover');let target=Math.floor(rnd()*M),z=reachSubset(subset,M,target);assert(z&&sumMod(z.reduce((s,b,i)=>s+b*subset[i],0),M)===target,'subset witness');coverChecks++;}
let cutTests=0,embed=0,outputs=0;
// This fixture uses a deliberately stronger finite two-coordinate dissociation bank; building the actual gate array at this scale is unnecessary.
for(let [N,l,k,t]of [[816,2,1,2],[1224,3,2,2]]){let h=40,h0=8,C={N,l,w:12,m:bank.length,M,bank,h,h0,q:Math.ceil(Math.sqrt(N-1)),ms:randomGroupFactors(N,seed)};
 for(let r=0;r<40;r++){let A=range(N).sort(()=>rnd()-.5).slice(0,N/2),S=new Set(A),B=range(N).filter(x=>!S.has(x)),f=Array(N).fill(-1),fg=range(l).map(()=>Array(h0).fill(-1)),c1=Array(h).fill(-1),c2=Array(h).fill(-1);
  for(let u of A.slice(0,Math.floor(N/20)).concat(B.slice(0,Math.floor(N/20))))f[u]=rnd()<.5?0:1;for(let F of fg)F[0]=1;for(let i=0;i<3;i++)c1[i]=i%2;
  let R=modularRestriction(C,A.filter(i=>f[i]===-1),B.filter(i=>f[i]===-1),f,fg,c1,c2,k,t);cutTests++;if(!R)continue;embed++;
  for(let v=0;v<10;v++){let X=range(k*t).map(()=>rnd()<.5?0:1),Y=range(k*t).map(()=>rnd()<.5?0:1),x=subInput(R,k,t,X,Y);assert(modularOutput(C,x)===seedValue(X,Y,k,t),'modular embedding');for(let i=0;i<N;i++)if(f[i]!==-1)assert(x[i]===f[i],'data fixed');for(let i=0;i<l;i++)assert(x[N+i*h0]===1,'flag fixed');outputs++;}
 }
}
return {assignments,gates,count:String(ct),dissChecks,coverChecks,cutTests,embed,outputs};
}
console.log(JSON.stringify({grouped:groupedAudit(),modular:modularAudit()},null,2));
