
const N=12, v=[...Array(N).keys()], weights=v.map(i=>16**i);
const E=(a,b)=>a<b?[a,b]:[b,a];
const sort=m=>m.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
const key=P=>P.reduce((a,[x,y])=>a+y*weights[x]+x*weights[y],0);
const pm=P=>{let a=new Int8Array(N).fill(-1);for(let [i,j] of P){a[i]=j;a[j]=i}return a;};
const mask=P=>P.reduce((a,[i,j])=>a|1<<i|1<<j,0);
function* M(S){if(!S.length){yield [];return;}
 for(let x of S.slice(1))for(let m of M(S.filter(y=>y!==S[0]&&y!==x)))yield [[S[0],x],...m];}
const A=[...M(v)], idx=new Map(A.map((a,i)=>[key(a),i])), inv=[];
for(let a=0;a<3;a++)for(let b=0;b<3;b++){let p=v.slice();for(let i=0;i<3;i++){p[i]=(i+a)%3;p[9+i]=9+(i+b)%3;}inv.push(p);}

const sel=(P,b)=>P.filter((_,i)=>b>>i&1);
const plant=idx.get(key([[0,9],[1,2],[3,5],[4,7],[6,8],[10,11]]))*32;
const O=new Map(), groups=[[0,1,2],[3,4],[5,6],[7,8],[9,10,11]];
for(let bm=0;bm<16;bm++){
 if((bm&9)!==9)continue; // preserve first and last red edges
 let s=0, L=[[]];
 for(let i=0;i<5;i++)if(i===4||!(bm>>i&1)){
  let p=s===i?groups[s].flatMap((u,j)=>groups[i].slice(j+1).map(v=>[u,v])):groups[s].flatMap(u=>groups[i].map(v=>[u,v]));
  L=L.flatMap(Q=>p.map(e=>[...Q,e]));s=i+1;
 }
 for(let Q of L){let m=mask(Q);if(!O.has(m))O.set(m,[]);O.get(m).push(pm(Q));}
}
function conn(U,V,p,n){
 if(!n)return true;
 let q=p, len=0;
 do {let x=U[q]; if(x<0)return false; q=V[x]; if(q<0)return false;len++;} while(q!==p&&len<=n);
 return q===p&&len===n;
}
const sc=new Map();
function sp(P){if(!P.length)return false;let k=key(P);if(!sc.has(k)){
 let us=pm(P);sc.set(k,(O.get(mask(P))??[]).some(q=>conn(us,q,P[0][0],P.length)));
 }return sc.get(k);}
const cc=new Map(), mc=new Map();
function comps(P){
 if(!P.length)return [[]];
 const k=key(P);if(cc.has(k))return cc.get(k);
 const m=mask(P), s=v.filter(i=>m>>i&1), u=pm(P);
 if(!mc.has(m))mc.set(m,[...M(s)].map(Q=>[Q,pm(Q)]));
 let ans=mc.get(m).filter(([Q,w])=>conn(u,w,s[0],P.length)).map(pair=>pair[0]);
 cc.set(k,ans);return ans;
}

const C=[[0,3],[1,4],[7,10],[8,11]];
const patch=[[[2,5],[6,9]],[[2,6],[5,9]],[[2,9],[5,6]]];
const pcount=k=>k?1+pcount(k&(k-1)):0;
const support=new Uint8Array(A.length*32);
for(let i=0;i<3;i++)for(let p of inv){
 const caps=C.concat(patch[i]).map(([a,b])=>E(p[a],p[b]));
 for(let z=1;z<64;z+=2){
  let patchSplit=(z>>4^z>>5)&1;
  if((1^(pcount(z)&1)^(i===2?patchSplit:0))===0)continue;
  let P=sel(caps,z),Q=sel(caps,63^z), portset=mask(P);
  for(let M0 of comps(P))for(let M1 of comps(Q)){
   let ix=idx.get(key(M0)+key(M1)), ms=A[ix],b=0;
   for(let j=0;j<6;j++)if(portset>>ms[j][0]&1)b|=1<<j;
   if(!(b&1))b^=63;
   support[ix*32+(b>>1)]^=1;
  }
 }
}
const counts=[0,0,0,0];
for(let i=0;i<support.length;i++)if(support[i]){
 const ms=A[i>>5],z=((i%32)<<1)|1;
 if(!sp(sel(ms,z))&&!sp(sel(ms,63^z)))throw Error("nonspliceable state");
 const l=pcount(z);counts[Math.min(l,6-l)]++;
}
if(counts.join()!=="0,3456,6912,2304"||support[plant]!==1)throw Error("missing plant");
console.log({counts,plant:support[plant]});
