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
  for(let i=0;i<3;i++){let z=t[i],a=t[(i+1)%3],b=t[(i+2)%3];deg[z]+=2;deg[a]++;deg[b]++;chosen.push({mode:2,edges:[[z,a],[z,b]],a,b,z});go(j+1);chosen.pop();deg[z]-=2;deg[a]--;deg[b]--;}
 }
 go(0);return factors;
}
function applySwitch(F,tris,repeats,eps){
 const n=tris.length*3,extra=new Map(repeats.map((i,j)=>[F.states[i].z,n+j])),adj=Array.from({length:n+repeats.length},()=>[]);
 function edge(a,b){adj[a].push(b);adj[b].push(a);}
 // zL is original z with incoming red, zR new vertex with outgoing red.
 for(let [a,b] of F.red){edge(extra.has(a)?extra.get(a):a,b);}
 for(let i=0;i<tris.length;i++){let st=F.states[i];if(repeats.includes(i)){let z=st.z,newz=extra.get(z),T=tris[i],idx=T.indexOf(z),next=T[(idx+1)%3],prev=T[(idx+2)%3];if(eps>>i&1)[next,prev]=[prev,next];edge(z,next);edge(newz,prev);}
  else for(let [a,b] of st.edges)edge(a,b);
 }
 if(adj.some(x=>x.length!==2))throw Error("bad switch degree");
 let seen=new Set([0]),q=[0];for(let a of q)for(let b of adj[a])if(!seen.has(b)){seen.add(b);q.push(b);}return seen.size===adj.length;
}
function evalLocal(F,tris,S,root){
 if(F.rm[root])return 0;let ones=F.states.flatMap((x,i)=>x.mode===1?[i]:[]),d=0,result=0;
 for(let i of ones){let st=F.states[i],T=tris[i],direct=0;for(let z of [st.a,st.b]){let other=z===st.a?st.b:st.a;let attachedLeft=T[(T.indexOf(z)+1)%3]===other;let omitLeft=F.rm[(z+tris.length*3-1)%(tris.length*3)]===1;if(attachedLeft===omitLeft)direct^=1;}if(direct^(S>>i&1))d|=1<<i;}
 for(let R=0;R<1<<ones.length;R++){let rep=ones.filter((x,j)=>R>>j&1);if(ones.some(i=>!rep.includes(i)&&!(d>>i&1)))continue;if(applySwitch(F,tris,rep,0))result^=1;}
 return result;
}
function literalVariants(tris,centers,bits,root){
 const n=tris.length*3,m=n+tris.length,adj=Array.from({length:m},()=>[]),extra=new Map(centers.map((i,j)=>[tris[j][i],n+j]));
 function edge(a,b,id){adj[a].push({b,id});adj[b].push({b:a,id});}
 let id=0,rootpair=null;for(let v=0;v<n;v++){let w=(v+1)%n,a=extra.has(v)?extra.get(v):v,b=w;if(v===root)rootpair=[a,b,id];edge(a,b,id++);}
 for(let i=0;i<tris.length;i++){let T=tris[i],z=T[centers[i]],a=T[(centers[i]+1)%3],b=T[(centers[i]+2)%3];edge(z,n+i,id++);if(bits>>i&1)[a,b]=[b,a];edge(z,a,id++);edge(n+i,b,id++);}
 let [s,t,rid]=rootpair,vis=new Uint8Array(m);vis[s]=vis[t]=1;let cnt=0;
 function walk(w,k){if(k===m){if(adj[w].some(x=>x.b===s&&x.id!==rid))cnt++;return;}for(let {b} of adj[w])if(!vis[b]){vis[b]=1;walk(b,k+1);vis[b]=0;}}
 walk(t,2);return cnt;
}
function shortcutVariant(F,tris,centers,eps,root){
 if(F.rm[root])return false;let rep=[];
 for(let i=0;i<tris.length;i++){let st=F.states[i],T=tris[i],z=T[centers[i]];if(st.mode===0)continue;if(st.mode===2){if(st.z!==z)return false;continue;}if(st.z===z){rep.push(i);continue;}let other=z===st.a?st.b:st.a,attachedLeft=T[(centers[i]+1)%3]===other;attachedLeft=attachedLeft!==!!(eps>>i&1);let omitLeft=F.rm[(z+tris.length*3-1)%(tris.length*3)]===1;if(attachedLeft!==omitLeft)return false;}
 return applySwitch(F,tris,rep,eps);
}
function allCenters(k){let a=[];for(let z=0;z<3**k;z++){let m=z;a.push(Array.from({length:k},()=>{let b=m%3;m=Math.floor(m/3);return b;}));}return a;}

function touchTree(F,tris){
 const n=tris.length*3,adj=Array.from({length:n},()=>[]);for(let [a,b] of [...F.red,...F.blue]){adj[a].push(b);adj[b].push(a);}let comp=new Int16Array(n).fill(-1),k=0;for(let a=0;a<n;a++)if(comp[a]<0){let q=[a];comp[a]=k;for(let u of q)for(let v of adj[u])if(comp[v]<0){comp[v]=k;q.push(v);}k++;}
 let parent=Array.from({length:k},(_,i)=>i);function root(a){while(parent[a]!==a)a=parent[a];return a;}
 let R=[];for(let i=0;i<tris.length;i++){let s=F.states[i];if(s.mode!==1)continue;let a=root(comp[s.a]),z=root(comp[s.z]);if(a!==z){parent[a]=z;R.push(i);}}
 return {connected:R.length===k-1,R,components:k};
}
function makeGeneralFactors(n,tris,M){
 const chosen=[],deg=new Int8Array(n),factors=[],mat=[];
 const allred=Array.from({length:n},(_,i)=>[i,(i+1)%n]);
 function go(j){
  if(j===tris.length){
    let rm=[];for(let a0=0;a0<2;a0++){let a=Array(n).fill(0);a[n-1]=a0;let last=a0,ok=true;for(let i=0;i<n;i++){let x=deg[i]-last;if(x<0||x>1){ok=false;break;}if(i===n-1&&x!==a0){ok=false;break;}a[i]=x;last=x;}if(!ok)continue;rm.push(a);}
    for(let r of rm){let red=allred.filter((e,i)=>!r[i]),blue=[...chosen.flatMap(x=>x.edges),...mat];let adj=Array.from({length:n},()=>[]);for(let [a,b] of [...red,...blue]){adj[a].push(b);adj[b].push(a);}if(adj.some(x=>x.length!==2))throw Error("degree");let seen=new Set(),cc=0;for(let i=0;i<n;i++)if(!seen.has(i)){cc++;let q=[i];seen.add(i);for(let v of q)for(let w of adj[v])if(!seen.has(w)){seen.add(w);q.push(w);}}factors.push({red,blue,mat:mat.map(x=>x.slice()),rm:r,cc,states:chosen.map(x=>({...x,edges:x.edges.map(y=>y.slice())}))});}return;
  }
  let t=tris[j];chosen.push({mode:0,edges:[]});go(j+1);chosen.pop();
  for(let i=0;i<3;i++){let a=t[i],b=t[(i+1)%3],z=t[(i+2)%3];deg[a]++;deg[b]++;chosen.push({mode:1,edges:[[a,b]],a,b,z});go(j+1);chosen.pop();deg[a]--;deg[b]--;}
  for(let i=0;i<3;i++){let z=t[i],a=t[(i+1)%3],b=t[(i+2)%3];deg[z]+=2;deg[a]++;deg[b]++;chosen.push({mode:2,edges:[[z,a],[z,b]],a,b,z});go(j+1);chosen.pop();deg[z]-=2;deg[a]--;deg[b]--;}
 }
 function goM(i){if(i===M.length){go(0);return;}goM(i+1);let [a,b]=M[i];deg[a]++;deg[b]++;mat.push(M[i]);goM(i+1);mat.pop();deg[a]--;deg[b]--;}
 goM(0);return factors;
}
function generalSwitch(n,F,tris,repeats,eps){
 const extra=new Map(repeats.map((i,j)=>[F.states[i].z,n+j])),adj=Array.from({length:n+repeats.length},()=>[]);
 function edge(a,b){adj[a].push(b);adj[b].push(a);}
 // zL is original z with incoming red, zR new vertex with outgoing red.
 for(let [a,b] of F.red){edge(extra.has(a)?extra.get(a):a,b);}
 for(let [a,b] of F.mat)edge(a,b);
 for(let i=0;i<tris.length;i++){let st=F.states[i];if(repeats.includes(i)){let z=st.z,newz=extra.get(z),T=tris[i],idx=T.indexOf(z),next=T[(idx+1)%3],prev=T[(idx+2)%3];if(eps>>i&1)[next,prev]=[prev,next];edge(z,next);edge(newz,prev);}
  else for(let [a,b] of st.edges)edge(a,b);
 }
 if(adj.some(x=>x.length!==2))throw Error("bad switch degree");
 let seen=new Set([0]),q=[0];for(let a of q)for(let b of adj[a])if(!seen.has(b)){seen.add(b);q.push(b);}return seen.size===adj.length;
}
function fixedVariant(n,F,tris,eps,root){
 if(F.rm[root])return false;let rep=[];
 for(let i=0;i<tris.length;i++){let st=F.states[i],T=tris[i],z=T[0];if(st.mode===0)continue;if(st.mode===2){if(st.z!==z)return false;continue;}if(st.z===z){rep.push(i);continue;}let other=z===st.a?st.b:st.a,left=T[1]===other;left=left!==!!(eps>>i&1);let omit=F.rm[(z+n-1)%n]===1;if(left!==omit)return false;}
 return generalSwitch(n,F,tris,rep,eps);
}
function fullPath(tris){const n=3*tris.length,blue=new Int16Array(n).fill(-1),red=new Int16Array(n).fill(-1);let count=0,feas=0,first=null;
 function go(t){if(t===tris.length){let run=0,p=-1;red.fill(-1);for(let i=0;i<n;i++){if(blue[i]>=0){if(run%2){red[i]=p;red[p]=i;}else p=i;run++;}else{if(run%2)return;run=0;}}if(run%2)return;feas++;
 let v=0,prev=-1,len=1;while(v!==n-1){let nx=[v-1,v+1,blue[v]].find(x=>x>=0&&x<n&&x!==prev&&x!==red[v]);if(nx===undefined||++len>n)return;prev=v;v=nx;}if(len===n){count++;if(!first)first={blue:Array.from(blue),red:Array.from(red)};}return;}
 let T=tris[t];for(let i=0;i<3;i++){let a=T[i],b=T[(i+1)%3];blue[a]=b;blue[b]=a;go(t+1);blue[a]=blue[b]=-1;}
 }go(0);return{count,feas,first};}
const assert=(x,m)=>{if(!x)throw Error(m)};let seed=0x38d87;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
function rand(n){while(true){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rng(i+1);[p[i],p[j]]=[p[j],p[i]];}let t=Array.from({length:n/3},(_,i)=>p.slice(3*i,3*i+3));if(t.every(T=>T.every((a,i)=>T.every((b,j)=>i===j||Math.abs(a-b)!==1&&Math.abs(a-b)!==n-1))))return t;}}
let stats={graphs:0,states:0,variants:0,rootChecks:0,nonhamOdd:0,allOneOdd:0};
for(let n of [6,9,12,15])for(let rr=0;rr<25;rr++){
 let t=rand(n),F=makeFactors(t),root=rng(n);stats.graphs++;stats.states+=F.length;
 for(let S=0;S<1<<t.length;S++){assert(F.reduce((a,f)=>a^evalLocal(f,t,S,root),0)===0,'poly parity');stats.rootChecks++;
  for(let f of F)if(f.cc>1&&evalLocal(f,t,S,root))stats.nonhamOdd++;
 }
 assert(F.filter(f=>!f.rm[root]&&f.cc===1&&f.states.every(x=>x.mode===1)).length%2===0,'fully active parity');
 if(n<=9)for(let c of allCenters(t.length))for(let s=0;s<1<<t.length;s++){assert(literalVariants(t,c,s,root)%2===0,'Thomason literal');stats.variants++;}
}
console.log('polynomial',JSON.stringify(stats));
seed=0x3daa;stats={graphs:0,literalVariantCounts:0,shortcutTests:0,ruleTests:0,localFactorChecks:0};
for(let n of [6,9,12])for(let rr=0;rr<10;rr++){let t=rand(n),F=makeFactors(t),root=rng(n),cs=allCenters(t.length);stats.graphs++;
 for(let c of cs)for(let e=0;e<1<<t.length;e++){let q=F.filter(x=>shortcutVariant(x,t,c,e,root)).length,act=literalVariants(t,c,e,root);assert(q===act,'exact lift count');stats.literalVariantCounts++;stats.shortcutTests+=F.length;}
 for(let trial=0;trial<4;trial++){let rule=t.map(()=>rng(8)),S=rule.reduce((a,b,i)=>a|(((b&1)^((b>>1)&1)^((b>>2)&1))<<i),0),ys=cs.map(c=>[c,c.reduce((m,x,i)=>m|((rule[i]>>x&1)<<i),0)]);for(let x of F){let p=ys.reduce((a,[c,e])=>a^Number(shortcutVariant(x,t,c,e,root)),0);assert(p===evalLocal(x,t,S,root),'one-bit compression');stats.localFactorChecks++;}stats.ruleTests++;}}
console.log('exact lifts',JSON.stringify(stats));
seed=0x52e9;stats={factors:0,connected:0,disconnected:0,treeLifts:0,allSwitches:0};
for(let n of [6,9,12,15])for(let q=0;q<20;q++){let t=rand(n);for(let F of makeFactors(t)){let r=touchTree(F,t);stats.factors++;if(r.connected){stats.connected++;for(let e=0;e<1<<r.R.length;e++){let eps=r.R.reduce((s,i,j)=>s|((e>>j&1)<<i),0);assert(applySwitch(F,t,r.R,eps),'tree lift');stats.treeLifts++;}}else{stats.disconnected++;let ones=F.states.flatMap((s,i)=>s.mode===1?[i]:[]);for(let m=0;m<1<<ones.length;m++){let R=ones.filter((x,j)=>m>>j&1);for(let e=0;e<1<<R.length;e++){let eps=R.reduce((s,i,j)=>s|((e>>j&1)<<i),0);assert(!applySwitch(F,t,R,eps),'disconnected lift');stats.allSwitches++;}}}}}
console.log('touch graph',JSON.stringify(stats));
seed=0x94a3;stats={graphs:0,factors:0,orientations:0,virtual:0,rootChecks:0};
function fixture(parts){let n=parts.reduce((a,b)=>a+b,0);while(true){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rng(i+1);[p[i],p[j]]=[p[j],p[i]];}let cs=[];for(let k of parts)cs.push(p.splice(0,k));if(cs.some(c=>c.some((v,i)=>Math.abs(v-c[(i+1)%c.length])===1||Math.abs(v-c[(i+1)%c.length])===n-1)))continue;let T=[],M=[];for(let c of cs){if(c.length%2){T.push([c[0],c[1],c.at(-1)]);for(let i=2;i<c.length-1;i+=2)M.push([c[i],c[i+1]]);}else for(let i=0;i<c.length;i+=2)M.push([c[i],c[i+1]]);}return {n,T,M};}}
for(let parts of [[5],[5,4],[5,5],[3,7],[3,5,4],[5,5,5],[7,7],[3,3,5,4]])for(let k=0;k<12;k++){let {n,T,M}=fixture(parts),F=makeGeneralFactors(n,T,M),root=rng(n);for(let x of F){let v=0;for(let e=0;e<1<<T.length;e++){v^=Number(fixedVariant(n,x,T,e,root));stats.orientations++;}assert(v===Number(!x.rm[root]&&x.cc===1&&x.states.every(s=>s.mode===1)),'fixed-center odd cycle parity');stats.factors++;}stats.graphs++;stats.virtual+=T.filter(t=>Math.abs(t[1]-t[2])===1||Math.abs(t[1]-t[2])===n-1).length;stats.rootChecks++;}
console.log('arbitrary odd components',JSON.stringify(stats));
const G=[[0,4,13],[1,6,14],[2,5,12],[3,8,10],[7,9,11]],path=fullPath(G);assert(path.feas===30&&path.count===0,'full activity path');
const T=[[1,10,5],[9,7,2],[8,11,4],[3,0,6]],F=makeFactors(T).filter(x=>x.states.every((s,i)=>i>=2||s.mode===0));assert(F.length===2&&F.filter(x=>x.cc===1).length===1,'active subset restriction');const X=F.find(x=>x.cc===2);assert(touchTree(X,T).connected&&applySwitch(X,T,[3],0),'invalid connected lift');
console.log('finite counterexamples',JSON.stringify({path,activeFactors:F.length,touchTree:touchTree(X,T)}));