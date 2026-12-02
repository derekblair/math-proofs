'use strict';
console.log((() => {
const check=(a,h)=>{if(!a)throw Error(h)};
const key=(u,v,n)=>Math.min(u,v)*n+Math.max(u,v);
const pairs=O=>O.map((u,i)=>[u,O[(i+1)%O.length]]);
function components(E,n){
 const A=Array.from({length:n},()=>[]),out=[],done=new Set();
 for(const[u,v]of E){A[u].push(v);A[v].push(u)}
 check(A.every(r=>r.length===2),'non-2-factor');
 for(let u=0;u<n;u++)if(!done.has(u)){
  let prev=-1,v=u,Q=[];
  do{Q.push(v);done.add(v);const w=A[v].find(x=>x!==prev);prev=v;v=w;}while(v!==u);
  out.push(Q);
 }
 return out;
}
function connected(E,n){
 let seen=1,old=0;while(seen!==old){old=seen;for(const[u,v]of E){const m=(1<<u)|(1<<v);if(seen&m)seen|=m;}}
 return seen===(1<<n)-1;
}
let named=null,cases=0,isolates=0,large=0,incidentR=0,allCuts=0;
function build(n,bs,Hprime){
 const C=pairs(Array.from({length:n},(_,i)=>i)),F=bs.flatMap(pairs),G=[...C,...F],Hp=pairs(Hprime),hp=new Set(Hp.map(e=>key(...e,n)));
 const Ap=G.filter(e=>!hp.has(key(...e,n)));
 const [s,r]=C.find(e=>hp.has(key(...e,n)))??[];
 if(s===undefined){check(components(F,n).length===1,'only edge-disjoint blue factor may work');return;}
 const root=F.find(([u,v])=>(u===s||v===s)&&!hp.has(key(u,v,n))),w=root.find(x=>x!==s);
 const O=components(F,n),P=components(Ap,n),xi=new Map(),psi=new Map();
 O.forEach((B,i)=>pairs(B).forEach(([u,v])=>xi.set(key(u,v,n),[i,v])));
 P.forEach((B,j)=>pairs(B).forEach(([u,v])=>psi.set(key(u,v,n),[j+O.length,v])));
 const ncomp=O.length+P.length,D=[],f=key(s,w,n),q=Array.from({length:ncomp},(_,i)=>i);
 const find=i=>q[i]===i?i:q[i]=find(q[i]);
 const common=[root,...F.filter(e=>key(...e,n)!==f&&!hp.has(key(...e,n)))];
 for(const e of common){const k=key(...e,n),[i,hi]=xi.get(k),[j,hj]=psi.get(k);
  if(find(i)===find(j))continue;q[find(i)]=find(j);D.push({e,k,i,j,hi,hj,parity:hi===hj?0:1});
 }
 check(D.length>=O.length&&D.length>=P.length&&D[0].k===f,'forest missed a factor or distinguished edge');
 const N=Array.from({length:ncomp},()=>[]);for(const d of D){N[d.i].push([d.j,d.parity]);N[d.j].push([d.i,d.parity]);}
 check(N.every(a=>a.length>0),'isolated component');
 const X=Array(ncomp).fill(-1);const orient=(i,b)=>{X[i]=b;for(const[j,t]of N[i]){
  if(X[j]<0)orient(j,b^t);else check(X[j]===(b^t),'parity cycle');
 }};
 orient(D[0].i,D[0].hi===s?0:1);
 X.forEach((a,i)=>{if(X[i]<0)orient(i,0)});
 const back=(e,v)=>e.find(x=>x!==v);
 const A=D.map(d=>{const a=X[d.i]?back(d.e,d.hi):d.hi,b=X[d.j]?back(d.e,d.hj):d.hj;
   check(a===b,'incompatible common anchor');return a;});
 check(A[0]===s&&new Set(A).size===A.length,'repeated anchor');
 check(new Set(D.flatMap(d=>d.e)).size===2*D.length,'forest cuts should be vertex-disjoint');
 if(n===14)named={s,r,w,cuts:D.map((d,i)=>[...d.e,A[i]])};
 if(A.includes(r))incidentR++;
 const a=n,b=n+1,bridges=[[a,b],[a,r],[a,w]],edgeSet=new Set(D.map(d=>d.k));edgeSet.add(key(s,r,n));
 const core=G.filter(e=>!edgeSet.has(key(...e,n))),links=A.map(v=>[b,v]);
 const verify=(H,K)=>{
  const red=H.filter(e=>key(...e,n)!==key(s,r,n)).concat(bridges.slice(0,2));
  const blue=K.filter(e=>!edgeSet.has(key(...e,n))).concat([bridges[2],...links]);
  const U=new Set([...core,...bridges,...links].map(e=>key(...e,n+2)));
  check(red.length===n+1&&blue.length===n+1&&U.size===2*n+2&&connected(red,n+2)&&connected(blue,n+2),'not spanning trees');
  const counts=Array(n+2).fill(0);
  for(const e of red.concat(blue))check(U.delete(key(...e,n+2)),'edge partition');
  for(const[u,v]of red){counts[u]++;counts[v]++;}
  check(counts.every((d,i)=>d===(i===s||i===b?1:2)),'red degree targets');
  const deg=Array(n).fill(0);for(const[u,v]of K){if(!edgeSet.has(key(u,v,n))){deg[u]++;deg[v]++;}}
  for(let u=0;u<n;u++)if(deg[u]===0){check(A.includes(u),'isolated path must be anchored');isolates++;}
 };
 verify(C,F);verify(Hp,Ap);
 if(D.length>O.length)large++;
 cases++;allCuts+=D.length;
}
const fixture=[[3,1,12],[0,2,10],[13,4,7],[11,6,8,5,9]];
build(14,fixture,[0,10,2,3,1,12,11,6,7,8,9,5,4,13]);check(large===1,'previous Hall obstruction not recovered');
let seed=0x5e2a9af1;const rand=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%m};
for(let n of [9,12])for(let z=0;z<5;z++){
 let F;
 for(let tries=0;tries<2000;tries++){
  const V=Array.from({length:n},(_,i)=>i);
  for(let i=n-1;i>0;i--){let j=rand(i+1);[V[i],V[j]]=[V[j],V[i]]}
  const C=Array.from({length:n/3},(_,i)=>V.slice(i*3,i*3+3));
  if(C.flatMap(pairs).every(([u,v])=>((u-v+n)%n!==1)&&((v-u+n)%n!==1))){F=C;break}
 }
 check(F,'fixture construction');
 const A=Array.from({length:n},(_,u)=>[(u+1)%n,(u+n-1)%n]);for(const[u,v]of F.flatMap(pairs)){A[u].push(v);A[v].push(u);}
 const Q=[0];let used=0;
 function walk(u,seen){if(used>=75)return;
  if(Q.length===n){if(Q[1]<u&&A[u].includes(0)&&!Q.every((v,i)=>v===i)){build(n,F,Q.slice());used++;}return;}
  for(const v of A[u])if(!(seen>>v&1)){Q.push(v);walk(v,seen|1<<v);Q.pop();}
 }
 walk(0,1);
}
return {cases,isolates,large,incidentR,allCuts,named};
})());
