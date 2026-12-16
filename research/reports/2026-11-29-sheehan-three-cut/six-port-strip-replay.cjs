
function ports(ps){if(!ps.length)return [[]];let [a,...r]=ps,out=ports(r);for(let i=0;i<r.length;i++)for(let q of ports(r.filter((_,j)=>j!==i)))out.push([[a,r[i]],...q]);return out;}
const canon=c=>c.map(([a,b])=>[Math.min(a,b),Math.max(a,b)]).sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
const skey=c=>canon(c).map(e=>e.join('')).join('|');
function children(c){let D=Array(6).fill(-1);for(let [a,b]of c){D[a]=b;D[b]=a;}if(D[0]===1)return [];let f=x=>x===2?0:x,other=c.filter(([a,b])=>a>=2&&b>=2).map(([a,b])=>[f(a),f(b)]),ends=[0,1].filter(a=>D[a]>=0).map(a=>f(D[a])),add=ends.length===0?[[1,2]]:ends.length===1?[[1],[2]]:[[]];
 return add.map(x=>canon(other.concat([ends.concat(x)])));}
function literal(n,c){let A=[0,0,1,n-2,n-1,n-1],w=c.map(([a,b])=>[A[a],A[b]]),E=[];for(let i=0;i<n;i++)for(let d=1;d<=2;d++)if(i+d<n)E.push([i,i+d]);let cnt=0;for(let z=0;z<(1<<E.length);z++){let deg=Array(n).fill(0),adj=Array.from({length:n},()=>[]),add=([a,b])=>{deg[a]++;deg[b]++;adj[a].push(b);adj[b].push(a);};w.forEach(add);for(let i=0;i<E.length;i++)if(z>>i&1)add(E[i]);if(deg.some(x=>x!==2))continue;let seen=new Set([0]),q=[0];for(let a of q)for(let b of adj[a])if(!seen.has(b)){seen.add(b);q.push(b);}if(seen.size===n)cnt++;}return cnt;}
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(r=>[x,...r]));}

function countExterior(m,E,A){let out=new Map();
 for(let z=0;z<(1<<E.length);z++){let adj=Array.from({length:m},()=>[]);for(let j=0;j<E.length;j++)if(z>>j&1){let [u,v]=E[j];adj[u].push(v);adj[v].push(u);}if(adj.some(a=>a.length>2))continue;
  let seen=new Set,comps=[];for(let i=0;i<m;i++)if(!seen.has(i)){let q=[i];seen.add(i);for(let u of q)for(let v of adj[u])if(!seen.has(v)){seen.add(v);q.push(v);}comps.push(q);}
  for(let b=1;b<64;b++){let d=adj.map(a=>a.length);for(let i=0;i<6;i++)if(b>>i&1)d[A[i]]++;if(d.some(x=>x!==2))continue;let c=[],ok=true;for(let q of comps){let ps=[];for(let i=0;i<6;i++)if(b>>i&1&&q.includes(A[i]))ps.push(i);if(ps.length!==2){ok=false;break;}c.push(ps);}if(ok){let k=skey(c);out.set(k,(out.get(k)||0)+1);}}
 }return out;}
function hostGraph(n,m,E,A){let edges=[];for(let i=0;i<n;i++)for(let d=1;d<=2;d++)if(i+d<n)edges.push([i,i+d]);for(let [u,v]of E)edges.push([n+u,n+v]);let P=[0,0,1,n-2,n-1,n-1];for(let i=0;i<6;i++)edges.push([P[i],n+A[i]]);return edges;}
function countHam(n,E){let adj=Array.from({length:n},()=>[]);for(let [u,v]of E){adj[u].push(v);adj[v].push(u);}if(adj.some(x=>x.length!==4||new Set(x).size!==4))throw Error('not simple quartic');let full=(1<<n)-1,ct=0;function go(v,seen){if(seen===full){if(adj[v].includes(0))ct++;return;}for(let w of adj[v])if(!(seen>>w&1))go(w,seen|1<<w);}go(0,1);if(ct%2)throw Error('orientation');return ct/2;}
function triCount(c,group){let A=Array(6);group.forEach((p,i)=>p.forEach(j=>A[j]=i));let E=[[0,1],[0,2],[1,2]],w=c.map(([a,b])=>[A[a],A[b]]),n=3,nc=0;for(let z=0;z<8;z++){let deg=Array(n).fill(0),adj=Array.from({length:n},()=>[]),add=([a,b])=>{deg[a]++;deg[b]++;adj[a].push(b);adj[b].push(a);};w.forEach(add);for(let i=0;i<3;i++)if(z>>i&1)add(E[i]);if(deg.some(x=>x!==2))continue;let seen=new Set([0]),q=[0];for(let a of q)for(let b of adj[a])if(!seen.has(b)){seen.add(b);q.push(b);}if(seen.size===n)nc++;}return nc;}

function transferAudit(){
let S=ports([0,1,2,3,4,5]).filter(x=>x.length),idx=new Map(S.map((c,i)=>[skey(c),i])),counts=S.map(c=>literal(4,c)),rows=[counts],E=S.map(c=>children(c).map(d=>{let x=idx.get(skey(d));if(x===undefined)throw Error('child');return x;}));
for(let d=1;d<12;d++){counts=E.map(L=>L.reduce((s,j)=>s+counts[j],0));rows.push(counts);}
let sig=S.map((_,i)=>rows.slice(0,7).map(r=>r[i])),uniq=[...new Set(sig.map(x=>x.join(',')))].map(x=>x.split(',').map(Number)).sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}),cl=sig.map(x=>uniq.findIndex(y=>y.join()===x.join())),freq=uniq.map((_,i)=>cl.filter(x=>x===i).length),rules=uniq.map((_,i)=>[...new Set(E.flatMap((L,j)=>cl[j]===i?[L.map(k=>cl[k]).sort((a,b)=>a-b).join(',')]:[]))]);
let zeros4=new Set(S.filter((_,i)=>rows[0][i]===0).map(skey)),zeros5=new Set(S.filter((_,i)=>rows[1][i]===0).map(skey)),special=S.filter((_,i)=>rows[0][i]===0&&rows[1][i]>0),per=[];
for(let p of perms([0,1,2,3,4,5])){const map=c=>skey(c.map(([a,b])=>[p[a],p[b]]));if(!S.every(c=>!zeros5.has(skey(c))||zeros4.has(map(c))))continue;if(special.some(c=>zeros4.has(map(c))))continue;let groups=[[p[0],p[1]],[p[4],p[5]]].map(x=>x.sort().join(''));let safe=groups.every(g=>g==="01"||g==="45");per.push({p,safe});}
let literalChecks=0;for(let n=4;n<=9;n++)for(let i=0;i<S.length;i++){if(literal(n,S[i])!==rows[n-4][i])throw Error('literal');literalChecks++;}
return {freq,rules,uniq,special,per,literalChecks,unique8:S.filter((_,i)=>rows[4][i]===1),order:S.map(skey),cl,E};
}
function hostAudit(){
let seed=139177,rnd=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32,S=ports([0,1,2,3,4,5]).filter(x=>x.length),R={"cl":[0,2,2,1,0,4,3,4,3,2,0,2,2,4,0,6,6,8,5,7,2,8,5,7,2,0,0,0,0,0,0,0,0,0,0,2,0,2,2,3,0,5,4,5,4,4,0,6,6,3,0,2,4,2,4,8,5,7,2,5,4,2,4,0,0,8,5,7,2,5,4,2,4,0,0],"uniq":[[0,0,0,0,0,0,0],[0,1,1,1,2,3,4],[1,1,1,1,1,1,1],[1,1,1,2,3,4,6],[1,1,2,3,4,6,9],[1,2,3,4,6,9,13],[1,3,3,5,5,7,7],[2,2,4,4,6,6,8],[2,3,4,6,9,13,19]],"order":["45","34","35","23","23|45","24","24|35","25","25|34","12","12|45","12|34","12|35","13","13|45","13|24","13|25","14","14|35","14|23","14|25","15","15|34","15|23","15|24","01","01|45","01|34","01|35","01|23","01|23|45","01|24","01|24|35","01|25","01|25|34","02","02|45","02|34","02|35","02|13","02|13|45","02|14","02|14|35","02|15","02|15|34","03","03|45","03|24","03|25","03|12","03|12|45","03|14","03|14|25","03|15","03|15|24","04","04|35","04|23","04|25","04|12","04|12|35","04|13","04|13|25","04|15","04|15|23","05","05|34","05|23","05|24","05|12","05|12|34","05|13","05|13|24","05|14","05|14|23"]},stats={hostChecks:0,exteriorPatches:0,traceCounts:0,totalHamilton:0};let groupings=ports([0,1,2,3,4,5]).filter(c=>c.length===3),triangle=[];
for(let g of groupings){let C=S.map(c=>triCount(c,g));triangle.push({g,newStates:S.filter((c,i)=>C[i]>0&&R.uniq[R.cl[i]][1]===0).map(skey),special:C[S.findIndex(c=>skey(c)==='23')]});}
for(let m=3;m<=6;m++)for(let rep=0;rep<20;rep++){let E=Array.from({length:m},(_,i)=>Array.from({length:m-i-1},(_,j)=>[i,i+j+1])).flat().sort(()=>rnd()-.5).slice(0,2*m-3),deg=Array(m).fill(0);E.forEach(([u,v])=>{deg[u]++;deg[v]++;});if(deg.some(x=>x>4))continue;let A=[];for(let i=0;i<m;i++)for(let j=deg[i];j<4;j++)A.push(i);if(A.length!==6)throw Error('stubs');A.sort(()=>rnd()-.5);if(A[0]===A[1]||A[4]===A[5])continue;
 let F=countExterior(m,E,A),prev=-1;stats.exteriorPatches++;stats.traceCounts += [...F.values()].reduce((a,b)=>a+b,0);
 for(let n of [4,5,6,8]){let ct=0;for(let i=0;i<S.length;i++)ct+=(F.get(skey(S[i]))||0)*R.uniq[R.cl[i]][n-4];let lit=countHam(n+m,hostGraph(n,m,E,A));if(ct!==lit||prev>ct)throw Error('host trace');prev=ct;stats.hostChecks++;stats.totalHamilton+=ct;}
}
return {stats,triangleStandard:triangle.find(x=>skey(x.g)==='01|23|45'),noTriangleUniversal:triangle.every(x=>!x.special||x.newStates.length>0)};
}
let t=transferAudit();console.log(JSON.stringify({freq:t.freq,rules:t.rules,unique8:t.unique8,special:t.special,per:t.per,literalChecks:t.literalChecks,host:hostAudit()},null,2));
