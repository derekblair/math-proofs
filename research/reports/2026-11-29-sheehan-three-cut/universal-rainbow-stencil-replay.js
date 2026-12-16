/* Exact eight-port uniqueness contradiction: independent enumeration and elimination. */
;
function* match(v){
 if(v.length===0){yield [];return;}
 const [a,...r]=v;for(let i=0;i<r.length;i++)for(const t of match(r.filter((_,j)=>i!==j)))yield [[a,r[i]],...t];
}
function* subset(a,k,i=0,p=[]){
 if(!k){yield p;return;}if(a.length-i<k)return;
 for(let j=i;j+k<=a.length;j++)yield* subset(a,k-1,j+1,[...p,a[j]]);
}
const bit=s=>s.reduce((m,i)=>m|(1<<i),0);
const ports=p=>p.flatMap(e=>e), ms=p=>bit(ports(p));
const norm=p=>p.map(([e,f])=>e<f?e+":"+f:f+":"+e).sort().join(",");
function connects(a,b){
 if(!a.length||!b.length||ms(a)!==ms(b))return false;
 const p=ports(a),found=new Set([p[0]]);
 for(let i=0;i<p.length;i++)for(const [x,y]of [...a,...b]){if(found.has(x))found.add(y);if(found.has(y))found.add(x);}
 return found.size===p.length;
}

function gen(t){
 const R=2*t+3,V=Array.from({length:R+3},(_,i)=>i),G=[[0,1,2],...Array.from({length:t},(_,i)=>[3+2*i,4+2*i]),[R,R+1,R+2]];
 let covers=Array.from({length:t+3},()=>[]);
 for(let m=0;m<1<<(t-1);m++){
   const edges=1|1<<t|(m<<1);let a=0,list=[[]];
   for(let j=0;j<=t+1;j++)if(j===t+1||!(edges>>j&1)){
    const opts=j===a?[...subset(G[j],2)]:G[a].flatMap(u=>G[j].map(v=>[u,v]));list=list.flatMap(p=>opts.map(e=>[...p,e]));a=j+1;
   }covers[list[0].length].push(...list);
 }
 const A=[];
 const rec=(i,tail,m)=>{
   if(i===t-1){A.push([...m,[tail,R]]);return;}
   const [a,b]=G[i+1];rec(i+1,tail,[...m,[a,b]]);rec(i+1,b,[...m,[tail,a]]);rec(i+1,a,[...m,[tail,b]]);
 };rec(1,2,[]);
 const caps=[];
 for(let l=0;l<3;l++)for(let r=0;r<3;r++){
  const f=k=>k<3?(k+l)%3:k>=R?R+(k-R+r)%3:k;
  for(const p of A){const C=[[0,3],[1,4],[G[t][0],R+1],[G[t][1],R+2],...p].map(e=>e.map(f));
   caps.push({C,face:C.flatMap((e,i)=>e.flatMap(v=>v<3||v>=R?[i]:[]))});}
 }
 return {V,R,G,covers,caps};
}
const cache=new Map();
function conn(a,b){if(!a.length)return !b.length;if(a.length===1)return b.length===1&&ms(a)===ms(b);
 const k=norm(a)+";"+norm(b);if(!cache.has(k))cache.set(k,connects(a,b));return cache.get(k);
}
function pre(caps,u){
 const R=[];
 for(const {C,face}of caps){
  const side=C.map(([x,y])=>Number((u>>x)&1));if(C.some(([x,y],i)=>side[i]!==((u>>y)&1)))continue;
  const vote=face.reduce((s,i)=>s^side[i],1);
  if(vote)R.push([C.filter((_,i)=>side[i]),C.filter((_,i)=>!side[i])]);
 }return R;
}
const weight=(a,b,L)=>L.reduce((p,[S,T])=>p^ +(conn(a,S)&&conn(b,T)),0);
const splice=(s,c)=>s.length&&(c[s.length]??[]).some(q=>conn(s,q));
const stats={allSmall:0,smallSupported:0,largeChecked:0,largeSupported:0,plantedOrders:0};
const small=gen(2);
for(const k of [0,2,4])for(const v of subset(small.V,k)){
 const w=small.V.filter(i=>!v.includes(i)),L=pre(small.caps,bit(v));
 for(const a of match(v))for(const b of match(w)){
  if(weight(a,b,L)){if(!splice(a,small.covers)&&!splice(b,small.covers))throw Error("small spill");stats.smallSupported++;}
  stats.allSmall++;
 }
}
let seed=72102;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
function shuffle(L){const S=[...L];for(let i=S.length-1;i>0;i--){const j=rnd(i+1);[S[i],S[j]]=[S[j],S[i]];}return S;}
for(let t=2;t<=7;t++){
 const z=gen(t),{V,R,G,covers,caps}=z,q=2*t+6;
 const cert=pre(caps,1|(1<<R));
 for(let j=0;j<32;j++){
  const f=shuffle(Array.from({length:t},(_,i)=>i+1));
  const B=[[1,2],[R+1,R+2],...f.map((i,j)=>[G[i][1],G[f[(j+1)%t]][0]])];
  if(weight([[0,R]],B,cert)!==1)throw Error("plant all orders");stats.plantedOrders++;
 }
 if(t<=3)continue;
 for(let j=0;j<320;j++){
  const C=caps[rnd(caps.length)].C,k=rnd(t+3),I=shuffle(Array.from({length:C.length},(_,i)=>i)).slice(0,k);
  const a=C.filter((_,i)=>I.includes(i)),b=C.filter((_,i)=>!I.includes(i));
  const re=p=>{const v=shuffle(ports(p));return Array.from({length:p.length},(_,i)=>[v[2*i],v[2*i+1]]);};
  const l=re(a),r=re(b);if(weight(l,r,pre(caps,ms(l)))){if(!splice(l,covers)&&!splice(r,covers))throw Error("larger spill");stats.largeSupported++;}
  stats.largeChecked++;
 }
}
if(stats.allSmall!==15120)throw Error("coverage");
console.log(JSON.stringify(stats));