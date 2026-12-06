
const assert=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t;}return a;};
function primitive(v){let g=v.reduce((s,x)=>gcd(s,x),0n);if(g===0n)return v;let p=v.find(x=>x!==0n);if(p<0n)g=-g;return v.map(x=>x/g);}
const pivot=v=>v.findIndex(a=>a!==0n),key=B=>B.map(v=>v.join(',')).join(';');
function extend(B,r){let v=primitive(r);for(let a of B){let p=pivot(a);if(v[p]!==0n){let t=v[p];v=primitive(v.map((x,j)=>a[p]*x-t*a[j]));}}let p=pivot(v);if(p<0)return B;let rows=B.map(a=>{if(a[p]===0n)return a;let t=a[p];return primitive(a.map((x,j)=>v[p]*x-t*v[j]));});rows.push(v);rows.sort((a,b)=>pivot(a)-pivot(b));return rows;}
function countRows(B,n,stat){if(!B.length)return 1n<<BigInt(n);if(B.some(r=>pivot(r)===n))return 0n;
 let free=range(n).filter(i=>!B.some(r=>pivot(r)===i));if(free.length<=Math.ceil(n/2)){stat.pivotCalls++;let ct=0n;for(let b=0;b<(1<<free.length);b++){let ok=true;for(let r of B){let p=pivot(r),z=r[n];for(let j=0;j<free.length;j++)if(b>>j&1)z+=r[free[j]];if(z!==0n&&z!==-r[p]){ok=false;break;}}if(ok)ct++;}return ct;}
 stat.mitmCalls++;let h=Math.floor(n/2),F=new Map();for(let x=0;x<(1<<h);x++){let q=B.map(r=>range(h).reduce((z,j)=>z+((x>>j&1)?r[j]:0n),0n)).join(',');F.set(q,(F.get(q)||0n)+1n);}let ct=0n;for(let y=0;y<(1<<(n-h));y++){let k=B.map(r=>-range(n-h).reduce((z,j)=>z+((y>>j&1)?r[h+j]:0n),r[n])).join(',');ct+=F.get(k)||0n;}return ct;}
function enumerate(g,n){let nodes=[{B:[],cnt:1n<<BigInt(n),active:[],edges:[]}],seen=new Map([['',0]]),edges=[],stats={mitmCalls:0,pivotCalls:0,candidates:0,maxRank:0};
 for(let i=0;i<nodes.length;i++){let u=nodes[i],target=new Set();for(let j=0;j<g.length;j++){let v=extend(u.B,g[j].r);if(v===u.B){u.active.push(j);continue;}let k=key(v),t=seen.get(k);if(t===undefined){stats.candidates++;let c=countRows(v,n,stats);if(c===0n){seen.set(k,-1);continue;}t=nodes.length;seen.set(k,t);nodes.push({B:v,cnt:c,active:[],edges:[]});stats.maxRank=Math.max(stats.maxRank,v.length);}
 if(t>=0&&!target.has(t)){target.add(t);u.edges.push({v:t,label:j});edges.push({u:i,v:t,label:j});}}
 }
 let x=nodes.map(u=>u.cnt),asc=edges.slice().sort((a,b)=>a.label-b.label);for(let e of asc)x[e.u]-=x[e.v];assert(x.every(v=>v>=0n)&&x.reduce((s,v)=>s+v,0n)===(1n<<BigInt(n)),'histogram mass');
 let z=x.slice();for(let e of asc.slice().reverse())z[e.u]+=z[e.v];assert(z.every((v,i)=>v===nodes[i].cnt),'zeta roundtrip');
 return {nodes,edges,hist:x,stats};}
function topCount(g,R,T){let c=0n;for(let i=0;i<R.nodes.length;i++){let s=R.nodes[i].active.reduce((z,j)=>z+g[j].w,0n);if(s>=T)c+=R.hist[i];}return c;}
function audit(g,n,T){let R=enumerate(g,n),M=new Map(R.nodes.map((u,i)=>[key(u.B),i])),lit=Array(R.nodes.length).fill(0n),ct=0n,tupleCounts=Array(R.nodes.length).fill(0n);
 for(let a=0;a<(1<<n);a++){let B=[],s=0n;for(let v of g){let z=v.r[n];for(let i=0;i<n;i++)if(a>>i&1)z+=v.r[i];if(z===0n){B=extend(B,v.r);s+=v.w;}}let k=M.get(key(B));assert(k!==undefined,'active span');lit[k]++;if(s>=T)ct++;}
 assert(lit.every((x,i)=>x===R.hist[i]),'literal histogram');assert(ct===topCount(g,R,T),'top count');
 let inc=0;for(let i=0;i<R.nodes.length;i++){let sum=0n;for(let j=0;j<R.nodes.length;j++){let B=R.nodes[j].B;if(R.nodes[i].B.every(r=>extend(B,r)===B)){sum+=lit[j];inc++;}}assert(sum===R.nodes[i].cnt,'direct inclusion');}
 // Independent increasing path counts in feasible flat poset.
 for(let i=0;i<R.nodes.length;i++){let path=Array(R.nodes.length).fill(0n);path[i]=1n;let asc=R.edges.slice().sort((a,b)=>a.label-b.label);for(let e of asc)path[e.v]+=path[e.u];
 for(let j=0;j<R.nodes.length;j++){let B=R.nodes[j].B,sub=R.nodes[i].B.every(r=>extend(B,r)===B);assert(path[j]===(sub?1n:0n),'unique rising path');}}
 return {ct:String(ct),flats:R.nodes.length,edges:R.edges.length,inc,...R.stats};}
function enumerateRaw(g,n,kmax){let nodes=[{B:[],cnt:1n<<BigInt(n),active:[],edges:[]}],seen=new Map([['',0]]),edges=[],stats={mitmCalls:0,pivotCalls:0,candidates:0,maxRank:0};
 for(let i=0;i<nodes.length;i++){let u=nodes[i],target=new Set();if(u.B.length>=kmax)continue;for(let j=0;j<g.length;j++){let v=extend(u.B,g[j].r);if(v===u.B){u.active.push(j);continue;}let k=key(v),t=seen.get(k);if(t===undefined){stats.candidates++;let c=countRows(v,n,stats);if(c===0n){seen.set(k,-1);continue;}t=nodes.length;seen.set(k,t);nodes.push({B:v,cnt:c,active:[],edges:[]});stats.maxRank=Math.max(stats.maxRank,v.length);}
 if(t>=0&&!target.has(t)){target.add(t);u.edges.push({v:t,label:j});edges.push({u:i,v:t,label:j});}}
 }
 return {nodes,edges,stats};}

function listRows(B,n){let out=[];if(B.some(r=>pivot(r)===n))return out;let free=range(n).filter(i=>!B.some(r=>pivot(r)===i));if(free.length<=Math.ceil(n/2)){for(let b=0;b<(1<<free.length);b++){let ok=true,a=0;for(let j=0;j<free.length;j++)if(b>>j&1)a|=1<<free[j];for(let r of B){let p=pivot(r),z=r[n];for(let j=0;j<free.length;j++)if(b>>j&1)z+=r[free[j]];if(z===-r[p])a|=1<<p;else if(z!==0n){ok=false;break;}}if(ok)out.push(a);}return out;}
 let h=Math.floor(n/2),F=new Map;for(let x=0;x<(1<<h);x++){let k=B.map(r=>range(h).reduce((z,j)=>z+((x>>j&1)?r[j]:0n),0n)).join(',');if(!F.has(k))F.set(k,[]);F.get(k).push(x);}for(let y=0;y<(1<<(n-h));y++){let k=B.map(r=>-range(n-h).reduce((z,j)=>z+((y>>j&1)?r[h+j]:0n),r[n])).join(',');for(let x of F.get(k)||[])out.push(x|(y<<h));}return out;}
const holds=(r,a,n)=>r[n]+range(n).reduce((s,i)=>s+((a>>i&1)?r[i]:0n),0n)===0n;
function repairedCount(g,n,k,T){let R=enumerateRaw(g,n,k),high=new Set,listed=0;for(let u of R.nodes)if(u.B.length===k){let a=listRows(u.B,n);assert(BigInt(a.length)===u.cnt,'list count');listed+=a.length;for(let x of a)high.add(x);}
 let x=R.nodes.map(u=>u.cnt),accepted=0n;
 for(let a of high){if(g.reduce((s,v)=>s+(holds(v.r,a,n)?v.w:0n),0n)>=T)accepted++;for(let i=0;i<R.nodes.length;i++)if(R.nodes[i].B.every(r=>holds(r,a,n)))x[i]--;}
 assert(x.every(v=>v>=0n),'corrected cumulative count');let asc=R.edges.slice().sort((a,b)=>a.label-b.label);for(let e of asc)x[e.u]-=x[e.v];assert(x.every(v=>v>=0n)&&x.reduce((a,b)=>a+b,BigInt(high.size))===1n<<BigInt(n),'repaired mass');
 for(let i=0;i<R.nodes.length;i++)if(R.nodes[i].active.reduce((s,j)=>s+g[j].w,0n)>=T)accepted+=x[i];return {ct:accepted,high:high.size,listed,flats:R.nodes.length};}


function bucketRectangles(B,n,id,A,Z){
 let h=Math.floor(n/2),L=new Map,R=new Map;
 for(let x=0;x<(1<<h);x++){let k=B.map(r=>range(h).reduce((z,j)=>z+((x>>j&1)?r[j]:0n),0n)).join(',');if(!L.has(k))L.set(k,[]);L.get(k).push(x);}
 for(let y=0;y<(1<<(n-h));y++){let k=B.map(r=>-range(n-h).reduce((z,j)=>z+((y>>j&1)?r[h+j]:0n),r[n])).join(',');if(!R.has(k))R.set(k,[]);R.get(k).push(y);}
 let occurrences=0;
 for(let [k,l] of L)if(R.has(k)){let r=R.get(k);A.set(id,l);Z.set(id,r);id++;occurrences+=l.length*r.length;}
 return {id,occurrences};
}
function basisIndices(B,g){
 let C=[],ids=[];
 for(let j=0;j<g.length;j++)if(extend(B,g[j].r)===B){let D=extend(C,g[j].r);if(D!==C){C=D;ids.push(j);}}
 assert(key(C)===key(B),'basis labels');return ids;
}
function countFastReplay(g,n,k,top){
 let raw=enumerateRaw(g,n,k),A=new Map,Z=new Map,id=0,occ=0,incidences=0,high=new Set,half=Math.floor(n/2);
 for(let u of raw.nodes)if(u.B.length===k){let ret=bucketRectangles(u.B,n,id,A,Z);id=ret.id;occ+=ret.occurrences;assert(BigInt(ret.occurrences)===u.cnt,'bucket mass');}
 // Independent definition of Boolean product, explicit on small fixtures only.
 for(let [b,L]of A){let R=Z.get(b);incidences+=L.length+R.length;for(let x of L)for(let y of R)high.add(x|(y<<half));}
 let low=raw.nodes.map((u,i)=>({u,i})).filter(x=>x.u.B.length<k),Lids=new Set(low.map(x=>x.i)),lam=raw.nodes.map(u=>u.B.length<k?BigInt(top(u.active)):0n);
 const es=raw.edges.filter(e=>Lids.has(e.u)&&Lids.has(e.v)).sort((a,b)=>b.label-a.label);
 for(let e of es)lam[e.v]-=lam[e.u]; // lower zeta inverse, descending labels.
 let predicted=0n;for(let {u,i}of low)predicted+=lam[i]*u.cnt;
 let labels=new Map(low.map(({u,i})=>[i,basisIndices(u.B,g)])),hit=0n,repair=0n,weighted=0n,ovChecks=0;
 let D=[];for(let x of high){let a=g.map(v=>holds(v.r,x,n));D.push(a.map(v=>!v));let active=a.flatMap((z,i)=>z?[i]:[]);hit+=BigInt(top(active));for(let {u,i}of low){let cond=labels.get(i).every(j=>a[j]);assert(cond===u.B.every(r=>holds(r,x,n)),'basis containment');if(cond)repair+=lam[i];}}
 // Recover the global signed correction by binary-weighted orthogonal pair counts.
 let bits=0;for(let {i}of low){let x=lam[i]<0n?-lam[i]:lam[i];bits=Math.max(bits,x.toString(2).length);}
 for(let b=0;b<bits;b++)for(let sign of [-1n,1n]){
  let W=low.filter(({i})=>lam[i]*sign>=0n&&((lam[i]*sign>>BigInt(b))&1n)===1n);
  let c=0n;for(let {i}of W)for(let d of D){ovChecks++;if(labels.get(i).every(j=>!d[j]))c++;}
  weighted+=sign*(1n<<BigInt(b))*c;
 }
 assert(weighted===repair,'weighted OV correction');
 let exact=0n,highLiteral=0;
 for(let x=0;x<(1<<n);x++){let B=[],active=[];for(let j=0;j<g.length;j++)if(holds(g[j].r,x,n)){active.push(j);B=extend(B,g[j].r);}let hi=B.length>=k;assert(hi===high.has(x),'high output support');if(hi)highLiteral++;else{let z=0n;for(let {u,i}of low)if(u.B.every(r=>holds(r,x,n)))z+=lam[i];assert(z===BigInt(top(active)),'lower inversion exact');}exact+=BigInt(top(active));}
 assert(predicted+hit-weighted===exact,'corrected total');
 return {exact:String(exact),F:raw.nodes.length,H:high.size,occ,incidences,low:low.length,ovChecks,bits};
}
let seed=820041,rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n},stats={fixtures:0,assignments:0,F:0,H:0,occ:0,incidences:0,low:0,ovChecks:0,maxBits:0},examples=[];
function check(g,n,k,t,rep){let p=a=>rep%3===0?Number((a.length%3)===1):Number(a.reduce((s,j)=>s+g[j].w,0n)>=t),r=countFastReplay(g,n,k,p);stats.fixtures++;stats.assignments+=2**n;for(let key of ['F','H','occ','incidences','low','ovChecks'])stats[key]+=r[key];stats.maxBits=Math.max(stats.maxBits,r.bits);return r;}
for(let n=3;n<=10;n++)for(let rep=0;rep<20;rep++){
 let g=range(5+rep%7).map(i=>({r:range(n+1).map(()=>BigInt(rand(7)-3)),w:BigInt(rand(11)-5)}));
 if(rep%4===0)g.push({r:g[0].r.map(x=>-3n*x),w:7n});
 if(rep%5===0)g.push({r:range(n+1).map(()=>0n),w:4n});
 for(let k=1;k<=3;k++)check(g,n,k,BigInt(rep%7-3),rep);
}
for(let n of [10,12,15]){
 let s=Math.floor(n/3),g=[];for(let j=s;j<n;j++)for(let v of [0,1])g.push({r:range(n+1).map(i=>i<s?BigInt(16*2**i):i===j?1n:i===n?-BigInt(v):0n),w:BigInt((j*2+v)%7-3)});
 let r=check(g,n,2,0n,1);examples.push({n,...r});
}
console.log(JSON.stringify({stats,examples}));
