const assert=require("node:assert/strict"),N=4,V=[0,1,2,3],E=[[0,1],[0,2],[0,4],[4,3],[1,5],[5,2],[1,6],[6,3],[2,7],[7,3]], name=new Map(E.map((p,i)=>[p.join(),i]));
let counts={},nzs=0,part=[0,0,0,0,0,0];
const sum=(vs,f)=>vs.reduce((s,v)=>s+f(v),0), U=V;
function record(z,v,n){assert.equal(v+0,z+0,n);counts[n]=(counts[n]||0)+1;}
function add(T,k,v){T.set(k,(T.get(k)||0)+v);}
for(let seed=1;seed<=32;seed++){
 let z=seed;const rnd=()=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return z>>>25;};
 const g=V.map(()=>V.map(()=>0));for(const a of V)for(const b of V)if(a<b)g[a][b]=g[b][a]=(seed%4===0||rnd()%5!==0)?1:0;
 const adj=a=>V.filter(b=>g[a][b]),rw=()=>rnd()%5-2,un=Array.from({length:8},()=>V.map(rw)),M=E.map(()=>V.map(a=>V.map(b=>g[a][b]?rw():0)));
 const w=(i,j,a,b)=>M[name.get([i,j].join())][a][b],p=(i,k,j,a,b,H=U)=>sum(H,t=>w(i,k,a,t)*un[k][t]*w(k,j,t,b));
 const P=[[0,4,3],[1,5,2],[1,6,3],[2,7,3]].map(([i,k,j])=>V.map(a=>V.map(b=>p(i,k,j,a,b))));
 const masks=[V.map(()=>V),...V.map(i=>V.map(j=>V.filter(x=>x!==(i+j+seed)%N)))];
 for(const [A,B,C,D] of masks){
  const im=[],Ds=[A,B,C,D,U,U,U,U];
  function literal(d,z){if(d===8)return z;return sum(Ds[d],v=>{let l=z*un[d][v];for(const [i,j] of E){if(i===d&&j<d)l*=w(i,j,v,im[j]);if(j===d&&i<d)l*=w(i,j,im[i],v);}im[d]=v;return l?literal(d+1,l):0;});}
  const x=literal(0,1);if(x)nzs++;
  const wa=(a,b,c)=>un[0][a]*un[1][b]*un[2][c]*w(0,1,a,b)*w(0,2,a,c)*P[1][b][c];
  const wd=(a,d)=>un[3][d]*P[0][a][d];
  let triple=new Map(),pair=new Map(),sole=new Map();
  for(const a of A)for(const b of B)if(g[a][b])for(const c of C)if(g[a][c])for(const u of adj(a)){
   for(const v of adj(b)){add(pair,[u,v,c].join(),wa(a,b,c)*w(0,4,a,u)*w(1,6,b,v));
    for(const t of adj(c))add(triple,[u,v,t].join(),wa(a,b,c)*w(0,4,a,u)*w(1,6,b,v)*w(2,7,c,t));}
   for(const t of adj(c))add(sole,[u,t,b].join(),wa(a,b,c)*w(0,4,a,u)*w(2,7,c,t));
  }
  let right=new Map(),right2=new Map(),rightD=new Map(),z0=0;
  for(const d of D)for(const u of adj(d))for(const v of adj(d))for(const t of adj(d)){
    const f=un[3][d]*un[4][u]*un[6][v]*un[7][t]*w(4,3,u,d)*w(6,3,v,d)*w(7,3,t,d);
    add(right,[u,v,t].join(),f);add(right2,[u,v].join()+":"+t,f);}
  for(const d of D)for(const u of adj(d))for(const t of adj(d))add(rightD,[u,t,d].join(),un[3][d]*un[4][u]*un[7][t]*w(4,3,u,d)*w(7,3,t,d));
  for(const [k,v] of triple)z0+=v*(right.get(k)||0);record(x,z0,"triple");
  for(const cap of [0,2,4]){let out=0;
   for(const [k,v] of pair){const [u,s,c]=k.split(",").map(Number);let key=[u,s].join(),list=V.filter(t=>right2.has(key+":"+t)); const isHeavy=list.length>cap;
     if(isHeavy)list=adj(c).filter(t=>right2.has(key+":"+t));let y=sum(list,t=>w(2,7,c,t)*(right2.get(key+":"+t)||0));out+=v*y;}
   record(x,out,"relaxed:"+cap);}
  let so=0;
  for(const [k,v] of sole){const [u,t,b]=k.split(",").map(Number);so+=v*sum(D,d=>P[2][b][d]*(rightD.get([u,t,d].join())||0));}record(x,so,"sole leaf");
  for(const [I,J] of [[[],[]],[U,U],[[0,2],[1,2]]]){
   const ii=U.filter(u=>!I.includes(u)),jj=U.filter(u=>!J.includes(u));let subtotal=0,hi=0;
   const maskPairs=[[I,J],[I,jj],[ii,J],[ii,jj]];
   for(let i=0;i<4;i++){const[L,R]=maskPairs[i];let c0=0;
     for(const a of A)for(const b of B)for(const c of C){
      let f;if(i===0){
       f=sum(L,t=>w(1,6,b,t)*un[6][t]*sum(R,u=>w(2,7,c,u)*un[7][u]*sum(D,d=>wd(a,d)*w(6,3,t,d)*w(7,3,u,d))));
      }else f=sum(D,d=>wd(a,d)*p(1,6,3,b,d,L)*p(2,7,3,c,d,R));
      c0+=wa(a,b,c)*f;
     } if(c0)part[i]++;subtotal+=c0;}
   record(x,subtotal,"pin A two-midpoint split");
   for(const u of I)for(const b of B)for(const c of C)
     hi+=un[1][b]*un[2][c]*un[4][u]*P[1][b][c]*sum(A,a=>un[0][a]*w(0,1,a,b)*w(0,2,a,c)*w(0,4,a,u))*sum(D,d=>un[3][d]*w(4,3,u,d)*P[2][b][d]*P[3][c][d]);
   let lo=sum(A,a=>sum(B,b=>sum(C,c=>wa(a,b,c)*sum(D,d=>un[3][d]*p(0,4,3,a,d,ii)*P[2][b][d]*P[3][c][d]))));
   if(hi)part[4]++;if(lo)part[5]++;record(x,lo+hi,"split AD");
   let o=0;
   for(const u of I)for(const a of A)for(const b of B)if(g[a][b]){
     const l=sum(D,d=>wd(a,d)*P[2][b][d]*w(7,3,u,d));
     const r=sum(C,c=>un[2][c]*w(0,2,a,c)*P[1][b][c]*w(2,7,c,u));
     o+=un[7][u]*un[0][a]*un[1][b]*w(0,1,a,b)*l*r;
   }
   o+=sum(A,a=>sum(B,b=>sum(C,c=>wa(a,b,c)*sum(D,d=>wd(a,d)*P[2][b][d]*p(2,7,3,c,d,ii)))));
   record(x,o,"split CD");
  }
 }
}
assert(nzs&&part.every(Boolean));console.log(JSON.stringify({counts,nonzeroFixtures:nzs,nonzeroMidpointBranches:part,total:Object.values(counts).reduce((a,b)=>a+b,0)}));
