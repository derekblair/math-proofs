
function pathSupports(T){let n=T.length*3,all=Array.from({length:n},()=>0),cnt=Array(T.length).fill(0),info=Array(n),out=[];
 for(let i=0;i<T.length;i++)for(let j=0;j<3;j++)info[T[i][j]]=[i,j];
 function go(v){if(v>=n){if(cnt.every(c=>c===0||c===2)){let s=T.map((t,i)=>cnt[i]===0?0:t.findIndex(x=>!all[x])+1);out.push(s);}return;}
  go(v+1);if(v+1>=n)return;let i=info[v][0],j=info[v+1][0];if(cnt[i]>=2||cnt[j]>=2||i===j&&cnt[i])return;
  all[v]=all[v+1]=1;cnt[i]++;cnt[j]++;go(v+2);cnt[i]--;cnt[j]--;all[v]=all[v+1]=0;
 }go(0);return out;}
function supportColumn(s){let C=0n;function go(i,k){if(i===s.length){C|=1n<<BigInt(k);return;}if(s[i])go(i+1,k*3+s[i]-1);else for(let j=0;j<3;j++)go(i+1,k*3+j);}go(0,0);return C;}
function dependence(S){let B=new Map();for(let i=0;i<S.length;i++){let v=supportColumn(S[i]),c=1n<<BigInt(i);while(v){let p=v.toString(2).length-1,b=B.get(p);if(!b){B.set(p,{v,c});break;}v^=b.v;c^=b.c;}if(!v)return S.filter((_,j)=>c>>BigInt(j)&1n);}return null;}
function randomT(n,rnd,disjoint=false){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[a[i],a[j]]=[a[j],a[i]];}let T=[];for(let i=0;i<n;i+=3)T.push(a.slice(i,i+3).sort((x,y)=>x-y));if(disjoint&&T.some(t=>t[1]===t[0]+1||t[2]===t[1]+1||t[0]===0&&t[2]===n-1))return null;return T;}

function redPathMatching(T,s){let n=T.length*3,v=Array(n).fill(false);for(let i=0;i<T.length;i++)if(s[i])for(let j=0;j<3;j++)if(j!==s[i]-1)v[T[i][j]]=true;let removed=[];for(let j=0;j<n;j++)if(v[j]){if(j+1>=n||!v[j+1])return null;removed.push(j);j++;}return removed;}
function connectedPath(T,s){let n=T.length*3,removed=redPathMatching(T,s);if(!removed)return false;let R=new Set(removed),adj=Array.from({length:n},()=>[]);for(let i=0;i<n-1;i++)if(!R.has(i)){adj[i].push(i+1);adj[i+1].push(i);}for(let i=0;i<T.length;i++)if(s[i]){let [a,b]=T[i].filter((_,j)=>j!==s[i]-1);adj[a].push(b);adj[b].push(a);}let seen=new Set([0]),q=[0];for(let v of q)for(let u of adj[v])if(!seen.has(u)){seen.add(u);q.push(u);}return seen.size===n;}
function insertDisjoint(T,S){let n=T.length*3,lab=Array(n);T.forEach((t,i)=>t.forEach(v=>lab[v]=i));let seq=[],extra=[];for(let i=0;i<n;i++){seq.push({orig:i,label:lab[i]});if(i<n-1&&lab[i]===lab[i+1]){let a=T.length+extra.length,b=a+1;extra.push(a,b);seq.push({label:a},{label:b},{label:a},{label:b});}}for(let a of extra)seq.push({label:a});let U=Array.from({length:T.length+extra.length},()=>[]);seq.forEach((x,i)=>U[x.label].push(i));return {T:U,S:S.map(s=>s.concat(extra.map(()=>3))),seq};}

function portsPairing(T,s){let n=T.length*3,p=2*(n-1),N=p+n,adj=Array.from({length:N},()=>[]),R=new Set(redPathMatching(T,s)),add=(u,v)=>{adj[u].push(v);adj[v].push(u);};
 for(let i=0;i<n-1;i++){let a=2*i,b=a+1;if(R.has(i))add(a,b);else{add(a,p+i);add(b,p+i+1);}}
 for(let i=0;i<T.length;i++)if(s[i]){let [a,b]=T[i].filter((_,j)=>j!==s[i]-1);add(p+a,p+b);}
 let ends=Array.from({length:p},(_,i)=>i).concat(p,p+n-1),id=new Map(ends.map((v,i)=>[v,i])),Q=new Int16Array(p+2).fill(-1);
 for(let i=0;i<ends.length;i++)if(Q[i]<0){let u=ends[i],prev=-1;while(true){let z=adj[u].filter(x=>x!==prev);if(!z.length)break;let v=z[0];prev=u;u=v;}let j=id.get(u);if(j===undefined||j===i)throw Error('pairing');Q[i]=j;Q[j]=i;}
 return Array.from(Q);}
function cyclesPair(Q,M){let n=Q.length,seen=new Uint8Array(n),c=0;for(let u=0;u<n;u++)if(!seen[u]){c++;let x=u;while(!seen[x]){seen[x]=1;let y=Q[x];seen[y]=1;x=M[y];}}return c;}
function randomM(p,rnd){let a=Array.from({length:p},(_,i)=>i);for(let i=p-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[a[i],a[j]]=[a[j],a[i]];}let M=new Int16Array(p+2);for(let i=0;i<p;i+=2){M[a[i]]=a[i+1];M[a[i+1]]=a[i];}M[p]=p+1;M[p+1]=p;return M;}
function scoreM(Q,M){let p=M.length-2,bad=0;for(let i=0;i<p;i+=2)if(M[i]===i+1)bad+=2;return Q.reduce((s,q)=>s+cyclesPair(q,M)-1,0)+bad;}
function searchM(Q,p,rnd,cap=200000){let M=randomM(p,rnd),best=null,bs=1e9,steps=0;
 for(let r=0;steps<cap;r++){M=randomM(p,rnd);let s=scoreM(Q,M);for(let t=0;t<20000&&steps++<cap;t++){if(s<bs){bs=s;best=Array.from(M);if(!s)return {score:bs,M:best,steps};}
   let a=Math.floor(rnd()*p),b=Math.floor(rnd()*p),c=M[a],d=M[b];if(a===b||c===b)continue;M[a]=b;M[b]=a;M[c]=d;M[d]=c;let z=scoreM(Q,M),temp=Math.max(.05,1.5*(1-t/20000));if(z<=s||rnd()<Math.exp((s-z)/temp))s=z;else{M[a]=c;M[c]=a;M[b]=d;M[d]=b;}
 }}return {score:bs,M:best,steps};}
function insertPorts(T,S,M){let n=T.length*3,p=2*(n-1),seq=[],lab=Array(n);T.forEach((t,i)=>t.forEach(v=>lab[v]=i));let newLab=Array(p),count=T.length;for(let i=0;i<p;i++)if(newLab[i]===undefined){newLab[i]=newLab[M[i]]=count++;}
 for(let i=0;i<n;i++){seq.push({lab:lab[i]});if(i<n-1){seq.push({lab:newLab[2*i]},{lab:newLab[2*i+1]});}}
 for(let j=T.length;j<count;j++)seq.push({lab:j});let U=Array.from({length:count},()=>[]);seq.forEach((x,i)=>U[x.lab].push(i));return {T:U,S:S.map(s=>s.concat(Array(count-T.length).fill(3)))};}

function partialPortsPairing(T,s,gaps){let n=T.length*3,p=2*gaps.length,N=p+n,adj=Array.from({length:N},()=>[]),R=new Set(redPathMatching(T,s)),add=(u,v)=>{adj[u].push(v);adj[v].push(u);},idx=new Map(gaps.map((x,i)=>[x,i]));
 for(let i=0;i<n-1;i++){let k=idx.get(i);if(k===undefined){if(!R.has(i))add(p+i,p+i+1);continue;}let a=2*k,b=a+1;if(R.has(i))add(a,b);else{add(a,p+i);add(b,p+i+1);}}
 for(let i=0;i<T.length;i++)if(s[i]){let [a,b]=T[i].filter((_,j)=>j!==s[i]-1);add(p+a,p+b);}
 let ends=Array.from({length:p},(_,i)=>i).concat(p,p+n-1),id=new Map(ends.map((v,i)=>[v,i])),Q=new Int16Array(p+2).fill(-1),seen=new Set;
 for(let i=0;i<ends.length;i++)if(Q[i]<0){let u=ends[i],prev=-1;seen.add(u);while(true){let z=adj[u].filter(x=>x!==prev);if(!z.length)break;let v=z[0];prev=u;u=v;if(seen.has(u))throw Error('cycle through port');seen.add(u);}let j=id.get(u);if(j===undefined||j===i)throw Error('pairing');Q[i]=j;Q[j]=i;}
 if(seen.size!==N)return null;return Array.from(Q);}
function partialInsert(T,S,gaps,M){let n=T.length*3,p=2*gaps.length,seq=[],lab=Array(n);T.forEach((t,i)=>t.forEach(v=>lab[v]=i));let newLab=Array(p),count=T.length,idx=new Map(gaps.map((x,i)=>[x,i]));for(let i=0;i<p;i++)if(newLab[i]===undefined){newLab[i]=newLab[M[i]]=count++;}
 for(let i=0;i<n;i++){seq.push({lab:lab[i]});let k=idx.get(i);if(k!==undefined)seq.push({lab:newLab[2*k]},{lab:newLab[2*k+1]});}
 for(let j=T.length;j<count;j++)seq.push({lab:j});let U=Array.from({length:count},()=>[]);seq.forEach((x,i)=>U[x.lab].push(i));return {T:U,S:S.map(s=>s.concat(Array(count-T.length).fill(3)))};}
function allMatch(p,cb){let M=new Int16Array(p+2).fill(-1);M[p]=p+1;M[p+1]=p;function go(){let i=M.indexOf(-1);if(i<0)return cb(M);for(let j=i+1;j<p;j++)if(M[j]<0&&Math.floor(i/2)!==Math.floor(j/2)){M[i]=j;M[j]=i;if(go())return true;M[i]=M[j]=-1;}return false;}return go();}

function redCycleSupport(T,s){let n=T.length*3,v=Array(n).fill(false);for(let i=0;i<T.length;i++)if(s[i])T[i].forEach((x,j)=>{if(j!==s[i]-1)v[x]=true;});let opts=[];for(let a0=0;a0<2;a0++){let r=[],z=a0,ok=true;for(let i=0;i<n;i++){let b=Number(v[i])-z;if(b<0||b>1){ok=false;break;}r.push(b);z=b;}if(ok&&z===a0)opts.push(r.flatMap((x,i)=>x?[i]:[]));}return opts;}
function cycleConnected(T,s){let n=T.length*3,opts=redCycleSupport(T,s);for(let rm of opts){let R=new Set(rm),adj=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(!R.has(i)){let j=(i+1)%n;adj[i].push(j);adj[j].push(i);}for(let i=0;i<T.length;i++)if(s[i]){let [u,v]=T[i].filter((_,j)=>j!==s[i]-1);adj[u].push(v);adj[v].push(u);}if(adj.some(a=>a.length!==2))throw Error('degree');let seen=new Set([0]),q=[0];for(let u of q)for(let v of adj[u])if(!seen.has(v)){seen.add(v);q.push(v);}if(seen.size===n)return true;}return false;}
function badInterval(T){let n=T.length*3,lab=Array(n);T.forEach((t,i)=>t.forEach(x=>lab[x]=i));for(let i=0;i<n;i++){let c=Array(T.length).fill(0),bad=0;for(let k=0;k<n-1;k++){let j=lab[(i+k)%n];if(c[j]===0)bad++;c[j]++;if(c[j]===3)bad--;if(!bad)return {start:i,len:k+1};}}return null;}
function weave(U,cutA,cutB,mask){let n=U.n,A=Array.from({length:n},(_,i)=>i),B=A.map(i=>i+n),parts=[A.slice(0,cutA+1),B.slice(0,cutB+1),A.slice(cutA+1),B.slice(cutB+1)],order=parts.flatMap((p,i)=>mask>>i&1?p.slice().reverse():p),pos=Array(n*2);order.forEach((v,i)=>pos[v]=i);let T=U.T.map(t=>t.map(v=>pos[v]).sort((a,b)=>a-b)).concat(U.T.map(t=>t.map(v=>pos[v+n]).sort((a,b)=>a-b)));
 let S=U.S.map(s=>s.map((a,i)=>a?T[i].indexOf(pos[U.T[i][a-1]])+1:0)),R=U.S.map(s=>s.map((a,i)=>a?T[i+U.T.length].indexOf(pos[U.T[i][a-1]+n])+1:0));return {T,S,R,order};}

function weaveK(U,k){let n=U.n,order=Array.from({length:k},(_,i)=>i*n);for(let i=0;i<k;i++)for(let v=1;v<n;v++)order.push(i*n+v);let pos=Array(n*k);order.forEach((v,i)=>pos[v]=i);let T=[];for(let i=0;i<k;i++)for(let t of U.T)T.push(t.map(v=>pos[i*n+v]).sort((a,b)=>a-b));return {T,order};}
function allMarked(){let S=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)S.push([a,1,2,2,0,b,c,d]);return S;}
const eqSet=(a,b)=>a.length===b.length&&a.every(x=>b.some(y=>x.join()===y.join()));
const restrictVar=s=>[s[0],s[5],s[6],s[7]];
function allChoices(k){let out=[];function go(a){if(a.length===k)out.push(a);else for(let i=1;i<=3;i++)go(a.concat(i));}go([]);return out;}
function comp(s,m){return s.every((v,i)=>v===0||v===m[i]);}
function proper(T){let n=T.length*3,all=T.flat();return new Set(all).size===n&&all.every(x=>x>=0&&x<n)&&T.every(t=>t.length===3&&t.every((u,i)=>t.every((v,j)=>i===j||(u+1)%n!==v&&(v+1)%n!==u)));}
function cycleWalk(T,s){let n=T.length*3,opts=redCycleSupport(T,s);if(opts.length!==1)return null;let R=new Set(opts[0]),adj=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(!R.has(i)){let j=(i+1)%n;adj[i].push(j);adj[j].push(i);}for(let i=0;i<T.length;i++)if(s[i]){let [u,v]=T[i].filter((_,j)=>j!==s[i]-1);adj[u].push(v);adj[v].push(u);}if(adj.some(a=>a.length!==2))return null;let out=[0],prev=-1,v=0;while(true){let u=adj[v].find(x=>x!==prev);if(u===0)break;if(out.includes(u))return null;out.push(u);prev=v;v=u;}return out.length===n?out:null;}

function audit(){
const R={"n":24,"T":[[6,18,23],[1,7,14],[8,16,20],[5,11,13],[0,12,15],[3,10,19],[4,17,22],[2,9,21]],"cols":570,"d":[[3,1,2,2,0,1,0,1],[3,1,2,2,0,1,1,1],[0,1,2,2,0,1,2,1],[1,1,2,2,0,1,2,1],[2,1,2,2,0,0,2,1],[3,1,2,2,0,0,3,1],[2,1,2,2,0,2,2,0],[3,1,2,2,0,2,3,0],[2,1,2,2,0,3,2,1],[3,1,2,2,0,3,3,1],[3,1,2,2,0,2,0,2],[3,1,2,2,0,2,1,2],[0,1,2,2,0,2,2,2],[1,1,2,2,0,2,2,2],[2,1,2,2,0,2,2,3],[3,1,2,2,0,2,3,3]],"connected":[false,false,false,true,false,true,false,true,true,true,false,true,true,true,false,true],"feasible":true,"tensor":true},U0={"n":39,"T":[[12,28,33],[3,13,22],[14,24,30],[11,19,21],[0,20,23],[5,18,29],[8,25,32],[4,17,31],[1,9,34],[2,26,35],[6,10,36],[7,15,37],[16,27,38]],"S":[[3,1,2,2,0,1,0,1,3,3,3,3,3],[3,1,2,2,0,1,1,1,3,3,3,3,3],[0,1,2,2,0,1,2,1,3,3,3,3,3],[1,1,2,2,0,1,2,1,3,3,3,3,3],[2,1,2,2,0,0,2,1,3,3,3,3,3],[3,1,2,2,0,0,3,1,3,3,3,3,3],[2,1,2,2,0,2,2,0,3,3,3,3,3],[3,1,2,2,0,2,3,0,3,3,3,3,3],[2,1,2,2,0,3,2,1,3,3,3,3,3],[3,1,2,2,0,3,3,1,3,3,3,3,3],[3,1,2,2,0,2,0,2,3,3,3,3,3],[3,1,2,2,0,2,1,2,3,3,3,3,3],[0,1,2,2,0,2,2,2,3,3,3,3,3],[1,1,2,2,0,2,2,2,3,3,3,3,3],[2,1,2,2,0,2,2,3,3,3,3,3,3],[3,1,2,2,0,2,3,3,3,3,3,3,3]],"connected":true,"disjoint":true,"cuts":[0,2,3,18,19,20,22,23,24,33,34,35,36,37]},P={"gaps":[0,3,4,8,17],"M":[4,8,5,6,0,2,3,9,1,7,11,10]};
const assert=(b,m)=>{if(!b)throw Error(m)};
let U=partialInsert(R.T,R.d,P.gaps,P.M);U.n=U.T.length*3;assert(JSON.stringify(U.T)===JSON.stringify(U0.T),'lift');
assert(proper(R.T)&&proper(U.T)&&!badInterval(U.T),'simple and no two-cut');
assert(eqSet(allMarked().filter(s=>!!redPathMatching(R.T,s)),R.d),'full 24 slice');
assert(eqSet(allMarked().filter(s=>!!redPathMatching(U.T,s.concat(Array(5).fill(3)))),R.d),'full 39 slice');
assert(U.S.every(s=>connectedPath(U.T,s)),'16 Hamilton paths');
let core=R.d.map(restrictVar),matches=allChoices(4),parity=matches.map(m=>core.filter(s=>comp(s,m)).length);assert(parity.every(x=>x%2===0),'E relation');
let G=weaveK(U,2),all=allMarked().map(s=>s.concat(Array(5).fill(3))),possible=0,H=0;assert(proper(G.T)&&!badInterval(G.T),'woven graph');
for(let s of all)for(let t of all){let z=s.concat(t),f=redCycleSupport(G.T,z);if(!f.length)continue;possible++;let p=cycleWalk(G.T,z);assert(p&&p.length===78,'all feasible marked Hamilton cycles');H++;}
assert(possible===256&&H===256,'complete product');
let v2=[];for(let a of core)for(let b of core)v2.push(a.concat(b));let zero=0n,marg=Array(8).fill(0n);for(let s of v2){let c=supportColumn(s);zero^=c;for(let i=0;i<8;i++)if(s[i])marg[i]^=c;}assert(zero===0n&&marg.every(x=>x===0n),'direct E+marg');
let k3=weaveK(U,3),n3=0;assert(proper(k3.T)&&!badInterval(k3.T),'three-copy no two-cut');for(let a of U.S)for(let b of U.S)for(let c of U.S){assert(cycleWalk(k3.T,a.concat(b,c))?.length===117,'three-copy Hamilton');n3++;}
let seed=44219,rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32,samples=0;for(let k of [4,5,8,12]){let V=weaveK(U,k);assert(proper(V.T)&&!badInterval(V.T),'large no two-cut');for(let i=0;i<100;i++){let s=[];for(let j=0;j<k;j++)s.push(...U.S[Math.floor(rnd()*16)]);assert(cycleWalk(V.T,s)?.length===39*k,'sampled large Hamilton');samples++;}}
return {base:24,marked:16,lift:39,reducedChoices:parity.length,parityCounts:parity.reduce((a,b)=>(a[b]=(a[b]||0)+1,a),{}),twoCopyCandidates:all.length**2,possible,H,threeCopyHamilton:n3,largeSamples:samples};
}
console.log(JSON.stringify(audit(),null,2));
