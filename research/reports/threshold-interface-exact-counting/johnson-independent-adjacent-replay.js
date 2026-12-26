/* Independent exact Johnson slice exchange repair. */
const pop=x=>{let p=0;while(x){x&=x-1;p^=1}return p};
const sum=(a,b)=>a+b;
const weights=(w,k)=>Array.from({length:1<<k},(_,mask)=>w.reduce((v,x,i)=>v+((mask>>i&1)?x:0),0));
const gval=(g,x)=>g.w.reduce((a,v,i)=>a+((x>>i&1)?v:0),0)>=g.b?g.c:0n;
function tr(g,v){return {w:g.w.map((x,i)=>v>>i&1?-x:x),b:g.w.reduce((a,x,i)=>a-(v>>i&1?x:0),g.b),c:g.c}}
function lb(a,x){let l=0,r=a.length;while(l<r){const m=(l+r)>>1;if(a[m]<x)l=m+1;else r=m}return l}

const hw=x=>{let n=0;while(x){x&=x-1;n++;}return n};
const C=(n,k)=>{if(k<0||k>n)return 0;let z=1;for(let i=1;i<=k;i++)z=z*(n+1-i)/i;return z};
const sw=(x,b)=>((x>>b^x>>(b+1))&1)?x^(3<<b):x;
const score=(g,x)=>g.reduce((z,h)=>z+gval(h,x),0n);
function countGroup(A,B,C,D,as,bs,w,k){
 let T=Array.from({length:k},()=>[]),P=Array.from({length:k},()=>[]);
 for(let i=0;i<A.length;i++)if(hw(i)<k)T[hw(i)].push([A[i],B[i]]);
 for(let i=0;i<C.length;i++){const j=w-hw(i);if(j>=0&&j<k)P[j].push([as-C[i],bs-D[i]]);}
 let out=0;
 for(let j=0;j<k;j++){
  const L=T[j].sort((a,b)=>b[0]-a[0]),R=P[j].sort((a,b)=>b[0]-a[0]);
  const s=[...new Set(L.map(x=>x[1]))].sort((a,b)=>a-b),F=Array(s.length+1).fill(0);
  let used=0;for(const [a,b]of R){while(used<L.length&&L[used][0]>=a){
   const c=L[used++][1];for(let i=lb(s,c)+1;i<F.length;i+=i&-i)F[i]++;
  }let v=0;for(let i=lb(s,b);i;i-=i&-i)v+=F[i];out+=used-v;}
 }
 return BigInt(out);
}
function pair(g,h,x,k,n,w){
 const f=t=>({w:t.w.slice(k),b:t.b-t.w.slice(0,k).reduce((z,y,i)=>z+((x>>i&1)?y:0),0)});
 const a=f(g),b=f(h),r=(n-k)>>1,s=n-k-r;
 return countGroup(weights(a.w.slice(0,r),r),weights(b.w.slice(0,r),r),weights(a.w.slice(r),s),weights(b.w.slice(r),s),a.b,b.b,w-hw(x),r+1);
}
const stat={circuits:0,slicePoints:0,energies:0,reported:0,affectedProfiles:0,overlaps:0,verifiedComponents:0};
function weightProfiles(lens,t){let off=0,sz=[];for(const l of lens){sz.push(((1<<l)-1)<<off);off+=l} const key=x=>sz.map(v=>hw(v&x)).join(",");
 const p=[];function go(i,r,code,k){if(i===lens.length){if(!r)p.push({key:k.join(","),rep:code,weights:k});return}
  const after=lens.slice(i+1).reduce(sum,0),b=sz[i]&-sz[i];for(let j=Math.max(0,r-after);j<=Math.min(r,lens[i]);j++)go(i+1,r-j,code|((1<<j)-1)*b,[...k,j]);
 }go(0,t,0,[]);return [p,key,sz];
}
function compressed(Q,groups,sizes,n,gen,V,T){
 const mark=new Set(),bad=new Map(gen.map(b=>[b,new Set()]));
 for(const [b,x]of groups){mark.add(x);bad.get(b).add(x);}
 const L=[];const volume=(a,len)=>sizes.reduce((z,m,i)=>z*C(hw(m&(len-1)),Q.weights[i]-hw(a&m)),1);
 function partition(lo,hi,marked){const v=volume(lo,hi-lo);if(!v)return;
  if(!marked.length||hi===lo+1){L.push([lo,hi,v]);return}
  const mid=(lo+hi)>>1;partition(lo,mid,marked.filter(x=>x<mid));partition(mid,hi,marked.filter(x=>x>=mid));}
 partition(0,1<<n,[...mark]);const p=L.map((_,i)=>i);
 const root=i=>{while(i!==p[i]){p[i]=p[p[i]];i=p[i];}return i};
 for(const b of gen){
  const im=[];
  L.forEach(([lo,hi],j)=>{const w=hi-lo;if(w===1<<(b+1)){for(let u=lo;u<hi;u+=w/2){const v=sw(u,b);im.push([v,v+w/2,j]);}}
   else{const v=(w<=1<<b)?sw(lo,b):lo;im.push([v,v+w,j]);}
  });
  im.sort((a,b)=>a[0]-b[0]);let i=0,j=0;
  while(i<im.length&&j<L.length){const [a,b0,k]=im[i],[c,d]=L[j],s=Math.max(a,c),e=Math.min(b0,d);
   if(s<e&&volume(s,e-s)&&!(L[k][1]===L[k][0]+1&&d===c+1&&bad.get(b).has(L[k][0]))){p[root(k)]=root(j);stat.overlaps++;}
   if(b0<=d)i++;if(d<=b0)j++;
  }
 }
 const U=new Map();for(let i=0;i<L.length;i++){const k=root(i),[lo,hi,v]=L[i],z=U.get(k)??{v:0,rep:-1};
  z.v+=v;for(let x=lo;z.rep<0&&x<hi;x++)if(V.has(x))z.rep=x;U.set(k,z);}
 const seen=new Set();
 for(const x of V.keys())if(!seen.has(x)){const q=[x];seen.add(x);
  for(let j=0;j<q.length;j++)for(const b of gen){const w=sw(q[j],b);if(!bad.get(b).has(q[j])&&!seen.has(w)){if(!V.has(w))throw Error("orbit");seen.add(w);q.push(w);}}
  const J=root(L.findIndex(([a,b])=>a<=x&&x<b));
  if(q.some(w=>root(L.findIndex(([a,b])=>a<=w&&w<b))!==J)||U.get(J)?.v!==q.length)throw Error("compressed component");
  stat.verifiedComponents++;
 }
 return [...U.values()].reduce((z,q)=>z+(V.get(q.rep)>=T?q.v:0),0);
}
let seed=17129884;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
for(let n=4;n<=9;n++)for(let f=0;f<8;f++){
 const t=f%2?n>>1:rnd(n+1),N=1<<n,b1=2+rnd(n-2),lens=b1<n?[b1,n-b1]:[n];
 const [profiles,key,sizes]=weightProfiles(lens,t),gen=Array.from({length:n-1},(_,i)=>i).filter(b=>sizes.some(m=>(m&(3<<b))===(3<<b)));
 const gates=Array.from({length:1+rnd(3)},()=>({w:Array.from({length:n},(_,j)=>j<b1?1:0),b:rnd(n),c:BigInt(rnd(13)-6)}));
 const pts=Array.from({length:N},(_,i)=>i).filter(x=>hw(x)===t);
 for(let i=0;i<f%5;i++){const x=pts[rnd(pts.length)];gates.push({w:Array.from({length:n},(_,j)=>x>>j&1?1:-1),b:t,c:BigInt(1+rnd(6))});}
 const val=new Map(pts.map(x=>[x,score(gates,x)])),bad=new Map();
 for(const b of gen){
  const D=gates.concat(gates.map(g=>({w:g.w.map((v,j)=>j===b?g.w[b+1]:j===b+1?g.w[b]:v),b:g.b,c:-g.c})));
  function scan(x,k){
   stat.energies++;const u=D.reduce((z,g)=>D.reduce((a,h)=>a+g.c*h.c*pair(g,h,x,k,n,t),z),0n);
   let v=0n;for(const y of pts)if((y&((1<<k)-1))===x){const d=val.get(y)-val.get(sw(y,b));v+=d*d;}
   if(u!==v)throw Error("slice energy");
   if(u){if(k===n){const q=key(x),z=bad.get(q)??[];z.push([b,x]);bad.set(q,z);stat.reported++;}else{scan(x,k+1);scan(x|(1<<k),k+1);}}
  }scan(0,0);
 }
 let z=0;const T=BigInt(rnd(9)-4);
 for(const p of profiles){
  const V=new Map([...val].filter(([x])=>key(x)===p.key));
  if(bad.has(p.key)){stat.affectedProfiles++;z+=compressed(p,bad.get(p.key),sizes,n,gen,V,T);}
  else z+=val.get(p.rep)>=T?V.size:0;
 }
 if(z!==[...val.values()].filter(s=>s>=T).length)throw Error("profile total");
 stat.circuits++;stat.slicePoints+=pts.length;
}
console.log(JSON.stringify(stat));