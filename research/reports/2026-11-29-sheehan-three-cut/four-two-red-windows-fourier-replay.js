
const N=12,V=[...Array(N).keys()],W=V.map(i=>16**i), enc=M=>M.reduce((s,[a,b])=>s+W[a]*b+W[b]*a,0), sort=(a,b)=>a<b?[a,b]:[b,a];
const mm=P=>P.reduce((s,[a,b])=>s|(1<<a)|(1<<b),0), sel=(P,b)=>P.filter((_,i)=>b>>i&1);
function* M(S){if(!S.length){yield [];return;}for(let x of S.slice(1))for(let Q of M(S.filter(u=>u!==S[0]&&u!==x)))yield [[S[0],x],...Q];}
function part(P){let t=new Int8Array(N).fill(-1); for(let [a,b] of P){t[a]=b;t[b]=a;}return t;}
function conn(p,q,s,n){if(!n)return true;let k=s,c=0;do{if(p[k]<0||q[p[k]]<0)return false;k=q[p[k]];c++;}while(k!==s&&c<n);return k===s&&c===n;}
const A=[...M(V)],idx=new Map(A.map((a,i)=>[enc(a),i]));
const perm=[];for(let z=0;z<81;z++)perm.push(V.map(i=>Math.floor(i/3)*3+(i%3+Math.floor(z/(3**Math.floor(i/3)))%3)%3));
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const gr=A.map(P=>perm.map(u=>{let Q=P.map(([a,b])=>sort(u[a],u[b])),ai=idx.get(enc(Q));return [ai,Q.map(e=>A[ai].findIndex(f=>eq(e,f)))];}));
const rep=new Int32Array(A.length*32).fill(-1), gi=new Int8Array(rep.length), ar=[], stabilizer=new Map();
for(let i=0;i<A.length;i++){
 if(gr[i].every(([j])=>j>=i))ar.push(i);
 for(let z=0;z<32;z++){
  let t=i*32+z;if(rep[t]>=0)continue;
  let b=z*2+1;
  let stab=[];
  for(let [g,[j,pr]] of gr[i].entries()){
   let k=0;for(let x=0;x<6;x++)if(b>>x&1)k|=1<<pr[x];
   if(!(k&1))k^=63;let dest=j*32+(k>>1);if(rep[dest]===-1){rep[dest]=t;gi[dest]=g;}if(dest===t)stab.push(g);
  }
  stabilizer.set(t,stab);
 }
}
const R0=[[0,9],[1,2],[3,6],[4,5],[7,8],[10,11]], plant=idx.get(enc(R0))*32+2, PRep=rep[plant];
const gps=[[0,1,2],[3,4,5],[6,7,8],[9,10,11]], comb=S=>S.flatMap((x,i)=>S.slice(i+1).map(y=>[x,y]));
const Opt=(L,R)=>L.flatMap(x=>R.map(y=>[[x,y]])).concat(comb(L).flatMap(p=>comb(R).map(q=>[p,q])));
const oc=new Map();for(let a of Opt(gps[0],gps[1]))for(let b of Opt(gps[2],gps[3])){
 let p=a.concat(b),z=mm(p);if(!oc.has(z))oc.set(z,[]);oc.get(z).push(part(p));}
const cache=new Map();
function sp(P){let opt=oc.get(mm(P));if(!opt)return false;let k=enc(P);if(!cache.has(k)){let p=part(P);cache.set(k,opt.some(q=>conn(p,q,P[0][0],P.length)));}return cache.get(k);}
let C=1;const id=new Int32Array(rep.length).fill(-1);id[PRep]=0;
for(let z=0;z<rep.length;z++)if(z===rep[z]&&z!==PRep){
 let E=A[z>>5],b=((z&31)<<1)|1;
 if(!sp(sel(E,b))&&!sp(sel(E,63^b)))id[z]=C++;
}
for(let z=0;z<rep.length;z++)id[z]=id[rep[z]];
const pc=new Map(), mc=new Map();
function comp(P){if(!P.length)return [[]];let k=enc(P);if(!pc.has(k)){let b=mm(P), u=part(P);if(!mc.has(b))mc.set(b,[...M(V.filter(i=>b>>i&1))].map(m=>[m,part(m)]));pc.set(k,mc.get(b).filter(([m,q])=>conn(u,q,P[0][0],P.length)).map(a=>a[0]));}return pc.get(k);}

const chars=[[0,0,0,0],[1,0,0,0],[1,1,0,0],[1,0,0,1],[1,0,1,0],[1,1,1,0],[1,1,1,1]];
const phi=chars.map(a=>perm.map((_,g)=>a.reduce((r,c,k)=>r+c*(Math.floor(g/(3**k))%3),0)%3));
const orbits=Array(C);
for(let t=0;t<rep.length;t++)if(rep[t]===t&&id[t]>=0)orbits[id[t]]=t;
const allowed=phi.map(q=>orbits.map(t=>stabilizer.get(t).every(g=>q[g]===0)));
const mul=(a,b,k)=>k===0?[a,b]:k===1?[b,a^b]:[a^b,a];
const pairs=comb([0,1,2,3,4,5]).concat([[0,0]]), pivs=chars.map(()=>new Map()), hits=chars.map(()=>false);
for(let i of ar){
 let E=A[i], R=chars.map(()=>pairs.map(()=>[0n,0n]));
 for(let b=1;b<64;b+=2){
  const p=sel(E,b),q=sel(E,63^b), bm=mm(p);
  const I=pairs.flatMap(([x,y],j)=>((b>>x^b>>y)&1)?[]:[j]);
  for(let a of comp(p))for(let c of comp(q)){
   let z=idx.get(enc(a)+enc(c)), T=A[z], k=0;for(let j=0;j<6;j++)if(bm>>T[j][0]&1)k|=1<<j;
   if(!(k&1))k^=63;
   let st=z*32+(k>>1),v=id[st];if(v<0)continue;let y=1n<<BigInt(v);const g=gi[st];
   for(let h=0;h<chars.length;h++)if(!hits[h]&&allowed[h][v]){
    let e=(3-phi[h][g])%3;
    for(let j of I){if(e!==1)R[h][j][0]^=y;if(e!==0)R[h][j][1]^=y;}
   }
  }
 }
 for(let h=0;h<chars.length;h++)if(!hits[h])for(let [x0,y0] of R[h]){
  let x=x0,y=y0,dict=pivs[h];
  while((x|y)>1n){
    let s=(x|y)&~1n,k=s&-s,t=dict.get(k);
    let exp=(x&k)?((y&k)?2:0):1;
    if(!t){dict.set(k,mul(x,y,(3-exp)%3));break;}
    let [a,b]=mul(...t,exp);x^=a;y^=b;
  }
  if((x|y)===1n){hits[h]=true;break;}
 }
}
console.log({reps:ar.length,vars:C,chars,active:allowed.map(a=>a.filter(Boolean).length),ranks:pivs.map(a=>a.size),hits});
