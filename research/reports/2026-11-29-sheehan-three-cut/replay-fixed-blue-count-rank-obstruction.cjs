'use strict';
console.log(((q=4,groups=2) => {
const n=12*q,key=(u,v)=>Math.min(u,v)*n+Math.max(u,v), pair=O=>O.map((a,i)=>[a,O[(i+1)%O.length]]);
const H0=pair([...Array(12).keys()]),F0=pair([7,5,1,11,2,8,3,9,0,10,6,4]),
 Rm=[[[8,9],[2,3]],[[10,11],[0,1]],[[6,7],[4,5]]],
 Bm=[[[8,2],[9,3]],[[10,0],[11,1]],[[6,4],[7,5]]];
const one=(E,k)=>E.map(x=>x.map(u=>u+12*k)), redCuts=new Set(Rm[0].map(x=>key(...x))),blueCuts=new Set(Bm[0].map(x=>key(...x)));
const localR=H0.filter(e=>!redCuts.has(key(...e))),localB=F0.filter(e=>!blueCuts.has(key(...e)));
const RS=[],BS=[];
for(let i=0;i<q;i++){
 const j=(i+1)%q,flip=i===q-1;
 RS.push([12*i+8,12*j+(flip?9:3)],[12*i+2,12*j+(flip?3:9)]);
}
for(let parity=0;parity<groups;parity++)for(let i=parity;i<q;i+=groups){
 const j=i+groups<q?i+groups:parity,flip=j===parity;
 BS.push([12*i+3,12*j+(flip?9:8)],[12*i+2,12*j+(flip?8:9)]);
}
const red=[...RS],blue=[...BS];
for(let i=0;i<q;i++){red.push(...one(localR,i));blue.push(...one(localB,i));}
const G=red.concat(blue);
const adj=E=>{let N=Array.from({length:n},()=>[]);for(let [u,v] of E){N[u].push(v);N[v].push(u);}return N;};
const N=adj(G),check=(p,m)=>{if(!p)throw Error(m)};
check(N.every(a=>a.length===4&&new Set(a).size===4),'simple quartic');
function order(E){
const a=adj(E),Q=[];let t=0,u=-1;
while(Q.length<n){Q.push(t);if(a[t].length!==2)return null;const v=a[t].find(s=>s!==u);u=t;t=v;if(t===0)return Q;}
return null;
}
const local=Array.from({length:12},()=>[]),ports=new Set([2,3,8,9]);for(const [u,v]of [...localR,...localB]){local[u].push(v);local[v].push(u);}
let localChecks=0,localDisconnections=0;
for(let m=0;m<1<<12;m++){
 const k=m.toString(2).replaceAll("0","").length;if(k>3)continue;
 let seen=m,pieces=0;
 for(let i=0;i<12;i++)if(!(seen>>i&1)){
  const Q=[i];seen|=1<<i;for(let j=0;j<Q.length;j++)for(const w of local[Q[j]])if(!(seen>>w&1)){seen|=1<<w;Q.push(w);}
  check(Q.some(v=>ports.has(v)),"local component misses all ports");pieces++;
 }
 if(k<=1)check(pieces===1,"single local deletion");if(pieces>1)localDisconnections++;localChecks++;
}
const O=order(red),bp=adj(blue);check(O?.length===n,"red Hamilton");
function comp(A){const S=new Set(),out=[];for(let x=0;x<n;x++)if(!S.has(x)){let Q=[x];S.add(x);for(let i=0;i<Q.length;i++)for(const y of A[Q[i]])if(!S.has(y)){Q.push(y);S.add(y);}out.push(Q.length);}return out}
check(JSON.stringify(comp(bp))===JSON.stringify(Array(groups).fill(n/groups)),"two blue groups");
function conn(i,j,k){const root=[...Array(n).keys()].find(v=>v!==i&&v!==j&&v!==k),seen=new Uint8Array(n),Q=[root];
 seen[root]=1;
 for(let t=0;t<Q.length;t++)for(const w of N[Q[t]])if(!seen[w]&&w!==i&&w!==j&&w!==k){seen[w]=1;Q.push(w);}
 return Q.length===n-3;}
let triples=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){check(conn(i,j,k),"not 4-connected");triples++;}
const pos=[];O.forEach((u,i)=>pos[u]=i);
const b=blue.map(([u,v])=>[pos[u],pos[v]]);
let shores=0,trivial=0,nontrivial=[];
function cut(i,j,k,l){
 const z=k===undefined?2:4,limit=4-z;
 const side=u=>(u>i&&u<=j)||(k!==undefined&&u>k&&u<=l);
 let e=0;for(const [u,v]of b){if(side(u)!==side(v))e++;if(e>limit)return;} 
 let t=j-i+(k===undefined?0:l-k);
 if(t===1||t===n-1){trivial++;return;}nontrivial.push(O.filter((u,p)=>side(p)));
}
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){cut(i,j);shores++;for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++){cut(i,j,k,l);shores++;}}
const variants=Array.from({length:4},(_,i)=>{
 const l=[0,...(i&1?[1]:[]),...(i&2?[2]:[])],used=new Set(l.flatMap(j=>Bm[j]).map(e=>key(...e)));
 return F0.filter(e=>!used.has(key(...e))).concat(l.flatMap(j=>Rm[j])).filter(e=>!redCuts.has(key(...e)));
});
let product=0,alternates=[];
const directed=E=>{const out=new Map(),A=adj(E),seen=new Set();for(let u=0;u<n;u++)if(!seen.has(u)){let p=-1,v=u;do{seen.add(v);const w=A[v].find(x=>x!==p);out.set(key(v,w),w);p=v;v=w;}while(v!==u);}return out};
for(let m=0;m<4**q;m++){
 const r=[...RS];for(let i=0;i<q;i++)r.push(...one(variants[Math.floor(m/4**i)%4],i));
 check(order(r)?.length===n,"alternate product");
 const es=new Set(r.map(e=>key(...e))), b=G.filter(e=>!es.has(key(...e)));
 check(JSON.stringify(comp(adj(b)))===JSON.stringify(Array(groups).fill(n/groups)),"alternate blue groups");
 alternates.push([es,directed(b)]);product++;
}
const br=directed(blue),rn=adj(red);let testedRows=0,nonzeroRows=0,rootSeam=0,visible=0;
 let seed=0x479f8acb;const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m};
 const gOf=u=>Math.floor(u/12)%groups;
 for(let t=0;t<256;t++){
 const s=rnd(n),r=rn[s][rnd(2)],w=bp[s][rnd(2)],sr=key(s,r),sw=key(s,w),dir=Array.from({length:groups},()=>rnd(2));
 if(Math.floor(s/12)!==Math.floor(r/12)||Math.floor(s/12)!==Math.floor(w/12))rootSeam++;
 dir[gOf(s)]=+(br.get(sw)!==s);
 const D=[[sw,s]], used=new Set([sw]);
 for(let g=0;g<groups;g++)if(g!==gOf(s)||t%3===0){
  const eligible=blue.filter(e=>gOf(e[0])===g&&!used.has(key(...e)));
  const z=eligible[rnd(eligible.length)],q=key(...z),a=br.get(q);
  used.add(q);D.push([q,dir[g]?z.find(u=>u!==a):a]);
 }
 let count=0;
 for(const [es,c]of alternates){
  const Hr=es.has(sr),Hw=es.has(sw);if(Hr===Hw)continue;
  const actual=[[(Hr?sw:sr),s],...D.slice(1)],orientation=Array(groups).fill(-1);let ok=true;
  for(const [e,h]of actual){const z=c.get(e);if(z===undefined){ok=false;break;}const a=gOf(h),b=+(z!==h);
   if(orientation[a]>=0&&orientation[a]!==b){ok=false;break;}orientation[a]=b;
  }
  if(ok&&orientation.every(z=>z>=0))count++;
 }
 if(count)nonzeroRows++;visible+=count;testedRows++;check(count%2===0,'root parity on multiple factor groups');
 }
return {localChecks,localDisconnections,testedRows,nonzeroRows,visible,rootSeam,n,q,triples,shores,trivial,nontrivial,product,blueCycles:comp(bp),RS,BS};
})(6,3));
