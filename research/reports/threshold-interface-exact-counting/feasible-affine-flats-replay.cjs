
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

function completeAudit(){
let seed=4421,rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32,stats={fixtures:0,assignments:0,flats:0,edges:0,inc:0,mitmCalls:0,pivotCalls:0,candidates:0,maxRank:0},samples=[];
function check(g,n,T){let z=audit(g,n,T);stats.fixtures++;stats.assignments+=2**n;for(let k of ['flats','edges','inc','mitmCalls','pivotCalls','candidates'])stats[k]+=z[k];stats.maxRank=Math.max(stats.maxRank,z.maxRank);return z;}
for(let n=2;n<=8;n++)for(let r=0;r<20;r++){let g=range(5+r%7).map(i=>({r:range(n+1).map(()=>BigInt(Math.floor(rnd()*7)-3)),w:BigInt(Math.floor(rnd()*7)-3)}));if(r%4===0)g.push({r:g[0].r.map(x=>3n*x),w:5n});if(r%5===0)g.push({r:Array(n+1).fill(0n),w:-1n});check(g,n,BigInt(r%5-2));}
for(let n of [8,10,12]){let s=3,m=1<<s,g=[];for(let j=0;j<m;j++)for(let t=0;t<3;t++){let r=range(n+1).map(i=>i<s?BigInt(100*(2**i)):i<n?BigInt(Math.floor(rnd()*5)-2):BigInt(-100*j+Math.floor(rnd()*5)-2));g.push({r,w:BigInt(t-1)});}let z=check(g,n,0n),B=[];for(let v of g)B=extend(B,v.r);assert(z.maxRank<=3,'local rank');samples.push({n,globalRank:B.length,...z});}
return {stats,samples};
}
function repairAudit(){
let seed=519,rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32,fixtures=0,high=0,listed=0,flats=0,assignments=0,samples=[];
for(let n=3;n<=9;n++)for(let rep=0;rep<20;rep++){let g=range(5+rep%6).map(()=>({r:range(n+1).map(()=>BigInt(Math.floor(rnd()*7)-3)),w:BigInt(Math.floor(rnd()*7)-3)})),T=BigInt(rep%5-2);let literal=0n;for(let a=0;a<(1<<n);a++)if(g.reduce((s,v)=>s+(holds(v.r,a,n)?v.w:0n),0n)>=T)literal++;
 for(let k=1;k<=3;k++){let z=repairedCount(g,n,k,T);assert(z.ct===literal,'repair count');fixtures++;assignments+=2**n;high+=z.high;listed+=z.listed;flats+=z.flats;}
}
for(let n of [9,12,15]){let s=Math.floor(n/2),g=range(n-s).map((_,i)=>({r:range(n+1).map(j=>j<s?BigInt(10*2**j):j===s+i?1n:0n),w:1n}));let z=repairedCount(g,n,2,2n);let literal=0n;for(let a=0;a<(1<<n);a++)if(g.reduce((s,v)=>s+(holds(v.r,a,n)?1n:0n),0n)>=2n)literal++;assert(z.ct===literal,'rare example');samples.push({n,...z,ct:String(z.ct)});}
return {fixtures,high,listed,flats,assignments,samples};
}
console.log(JSON.stringify({complete:completeAudit(),repair:repairAudit()},null,2));
