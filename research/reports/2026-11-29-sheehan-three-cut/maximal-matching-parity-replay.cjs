'use strict';
function makeFactors(tris){
 const n=tris.length*3,chosen=[],deg=new Int8Array(n),factors=[];
 const allred=Array.from({length:n},(_,i)=>[i,(i+1)%n]);
 function go(j){
  if(j===tris.length){
    let rm=[];for(let a0=0;a0<2;a0++){let a=Array(n).fill(0);a[n-1]=a0;let last=a0,ok=true;for(let i=0;i<n;i++){let x=deg[i]-last;if(x<0||x>1){ok=false;break;}if(i===n-1&&x!==a0){ok=false;break;}a[i]=x;last=x;}if(!ok)continue;rm.push(a);}
    for(let r of rm){let red=allred.filter((e,i)=>!r[i]),blue=chosen.flatMap(x=>x.edges);let adj=Array.from({length:n},()=>[]);for(let [a,b] of [...red,...blue]){adj[a].push(b);adj[b].push(a);}if(adj.some(x=>x.length!==2))throw Error("degree");let seen=new Set(),cc=0;for(let i=0;i<n;i++)if(!seen.has(i)){cc++;let q=[i];seen.add(i);for(let v of q)for(let w of adj[v])if(!seen.has(w)){seen.add(w);q.push(w);}}factors.push({red,blue,rm:r,cc,states:chosen.map(x=>({...x,edges:x.edges.map(y=>y.slice())}))});}return;
  }
  let t=tris[j];chosen.push({mode:0,edges:[]});go(j+1);chosen.pop();
  for(let i=0;i<3;i++){let a=t[i],b=t[(i+1)%3],z=t[(i+2)%3];deg[a]++;deg[b]++;chosen.push({mode:1,edges:[[a,b]],a,b,z});go(j+1);chosen.pop();deg[a]--;deg[b]--;}
 }
 go(0);return factors;
}

function column(F,T,marg=true){let k=T.length,d=F.states.map((s,i)=>s.mode?T[i].indexOf(s.z)+1:0),w=1n;if(marg)for(let i=0;i<k;i++)if(d[i])w|=1n<<BigInt(i+1);let C=0n;function go(i,m){if(i===k){C|=w<<BigInt(m*(marg?k+1:1));return;}if(d[i])go(i+1,m*3+d[i]-1);else for(let j=0;j<3;j++)go(i+1,m*3+j);}go(0,0);return C;}
function rank(T,F,marg=true){let B=new Map(),r=0,dep=0,alt=0n;for(let f of F){if(f.states.every(s=>s.mode===0))continue;let v=column(f,T,marg);if(f.cc===1)alt^=v;while(v){let p=v.toString(2).length-1,b=B.get(p);if(b===undefined){B.set(p,v);r++;break;}v^=b;}if(!v)dep++;}return {r,dep,altWitness:alt!==0n};}
const assert=(x,m)=>{if(!x)throw Error(m)};const T=[[0,2,7],[1,6,11],[3,8,13],[4,9,12],[5,10,14]],dep=[[0,1,2,2,2],[3,0,2,2,2],[3,3,2,2,2],[3,2,2,2,2],[1,1,2,2,2],[2,0,1,1,1],[2,0,1,2,2],[2,3,1,0,2],[2,3,1,3,2],[2,3,1,1,0],[2,3,1,1,3],[2,1,0,2,2],[2,1,3,2,2],[2,1,1,1,1],[2,2,1,1,1],[2,2,1,2,2]];
function key(F,T){return F.states.map((s,i)=>s.mode?T[i].indexOf(s.z)+1:0).join(',');}
let F=makeFactors(T).filter(x=>!x.states.every(s=>!s.mode)),r0=rank(T,F,false),r1=rank(T,F,true);
assert(F.length===85&&r0.r===84&&r1.r===85,'dependency ranks');
let cols=dep.map(s=>F.find(f=>key(f,T)===s.join(',')));assert(cols.every(Boolean)&&new Set(cols).size===16,'dependency support');assert(cols.filter(f=>f.cc===1).length===6,'six connected');
assert(cols.reduce((a,f)=>a^column(f,T,false),0n)===0n,'total dependency');
assert(cols.reduce((a,f)=>a^column(f,T,true),0n)!==0n,'marginals separate');
console.log(JSON.stringify({r0,r1,dependency:cols.length,connected:6}));
const grid=Array.from({length:64},(_,x)=>{let a=x>>4,b=(x>>2)&3,c=x&3;let z=Number(b===0)^Number(c===0);return a===3?1^z:z;});assert(grid.reduce((a,b)=>a+b,0)===28,'sharp weight');let parity=0,tests=0;
for(let m0=1;m0<=3;m0++)for(let m1=1;m1<=3;m1++)for(let m2=1;m2<=3;m2++){let m=[m0,m1,m2],v=[0,0,0,0];for(let x=0;x<64;x++){let s=[x>>4,(x>>2)&3,x&3];if(grid[x]&&s.every((z,i)=>!z||z===m[i])){v[0]^=1;for(let i=0;i<3;i++)if(s[i])v[i+1]^=1;}}assert(v.every(z=>z===0),'sharp code marginals');tests++;}
for(let d=0;d<3;d++)for(let x=0;x<64;x++)if(!(x>>(2*d)&3))assert([0,1,2,3].some(z=>!grid[x|(z<<(2*d))]),'sharp full-fiber absence');console.log(JSON.stringify({sharpWeight:28,tests}));
let seed=0x53f8;const rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;};
function rand(n){while(true){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rng(i+1);[p[i],p[j]]=[p[j],p[i]];}let t=Array.from({length:n/3},(_,i)=>p.slice(3*i,3*i+3));if(t.every(T=>T.every((a,i)=>T.every((b,j)=>i===j||Math.abs(a-b)!==1&&Math.abs(a-b)!==n-1))))return t;}}
for(let n of [6,9,12,15,18,21]){let total=0,dep=0,wit=0;for(let j=0;j<30;j++){let T=rand(n),F=makeFactors(T),r=rank(T,F,true);total+=F.length-1;dep+=r.dep;wit+=Number(r.altWitness);}console.log(JSON.stringify({n,total,dep,wit}));}
function census(n,cap,mode){let T=[],used=new Uint8Array(n),cnt=0,columns=0,dep=0,ex=null,noWitness=0;function go(){if(cnt>=cap||ex)return;let a=used.indexOf(0);if(a<0){cnt++;let f=makeFactors(T);if(mode==='path')f=f.filter(x=>!x.rm[n-1]);let r=rank(T,f,mode==='marg');let d=r.dep;
 if(mode==='path'){// rank() omits plant, independently insert plant to test full path rank
  let B=new Map();d=0;for(let F of f){let v=column(F,T,false);while(v){let p=v.toString(2).length-1,b=B.get(p);if(b===undefined){B.set(p,v);break;}v^=b;}if(!v)d++;}
 }
 columns+=mode==='path'?f.length:f.length-1;dep+=d;if(!r.altWitness)noWitness++;if(d)ex={T:T.map(t=>t.slice()),r};return;}used[a]=1;for(let b=a+2;b<n;b++)if(!used[b]&&!(a===0&&b===n-1)){used[b]=1;for(let c=b+2;c<n;c++)if(!used[c]&&!(a===0&&c===n-1)){used[c]=1;T.push([a,b,c]);go();T.pop();used[c]=0;if(ex||cnt>=cap)break;}used[b]=0;if(ex||cnt>=cap)break;}used[a]=0;}
go();return {n,cnt,columns,dep,noWitness,ex};}
if(process.argv.includes('--census')){for(let n of [6,9,12,15]){let r=census(n,20000,'total');console.log(JSON.stringify(r));if(r.ex)break;}console.log(JSON.stringify(census(15,30000,'marg')));console.log(JSON.stringify(census(15,20000,'path')));}
