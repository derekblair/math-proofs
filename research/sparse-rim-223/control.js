const assert=require("node:assert/strict"),V=[0,1,2,3],U=V,
 E=[[0,1],[0,2],[1,2],[0,4],[4,3],[1,5],[5,3],[2,6],[6,7],[7,3]],MapEdge=new Map(E.map(([a,b],i)=>[[a,b].join(),i]));
const sum=(dom,F)=>dom.reduce((z,v)=>z+F(v),0), add=(d,k,v)=>d.set(k,(d.get(k)||0)+v);
let chk={},nz=0,parts=[0,0,0];
const check=(n,x,y)=>{assert.equal(x+0,y+0,n);chk[n]=(chk[n]||0)+1;};
for(let seed=1;seed<=48;seed++){
 let s=seed;const rnd=()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s>>>26;};
 const g=V.map(()=>V.map(()=>0));for(let i of V)for(let j of V)if(i<j)g[i][j]=g[j][i]=(seed%4===0||rnd()%5!==0)?1:0;
 const adj=a=>V.filter(b=>g[a][b]),rw=()=>rnd()%5-2,un=Array.from({length:8},()=>V.map(rw)),G=E.map(()=>V.map(a=>V.map(b=>g[a][b]?rw():0)));
 const w=(i,j,a,b)=>G[MapEdge.get([i,j].join())][a][b],p=(i,k,j,a,b,H=U)=>sum(H,t=>w(i,k,a,t)*un[k][t]*w(k,j,t,b)),
 P=(i,a,d,H=U)=>p(i,4+i,3,a,d,H), Q=(c,y,X=U)=>p(2,6,7,c,y,X),
 R=(c,d,X=U,Y=U)=>sum(Y,y=>Q(c,y,X)*un[7][y]*w(7,3,y,d));
 const mask=[V.map(()=>V),...V.map(i=>V.map(j=>V.filter(x=>x!==(i+j+seed)%4)))];
 for(const [A,B,C,D] of mask){
  const Ds=[A,B,C,D,U,U,U,U],im=[];
  function lit(i,z){if(i===8)return z;return sum(Ds[i],v=>{let f=z*un[i][v];for(const [a,b] of E){if(a===i&&b<i)f*=w(a,b,v,im[b]);if(b===i&&a<i)f*=w(a,b,im[a],v);}im[i]=v;return f?lit(i+1,f):0;});}
  const ref=lit(0,1);if(ref)nz++;
  const tri=(a,b,c)=>un[0][a]*un[1][b]*un[2][c]*w(0,1,a,b)*w(0,2,a,c)*w(1,2,b,c);
  const sumtri=F=>sum(A,a=>sum(B,b=>sum(C,c=>tri(a,b,c)*F(a,b,c))));
  const longPinY=Y=>sum(Y,y=>{
    const H=d=>un[3][d]*w(7,3,y,d), dot=(a,b)=>sum(D,d=>H(d)*P(0,a,d)*P(1,b,d));
    return un[7][y]*sumtri((a,b,c)=>Q(c,y)*dot(a,b));});
  const longPinX=(X,Y)=>sum(X,x=>sum(A,a=>sum(B,b=>{
    const l=sum(C,c=>tri(a,b,c)*w(2,6,c,x)), r=sum(D,d=>un[3][d]*P(0,a,d)*P(1,b,d)*p(6,7,3,x,d,Y));
    return un[6][x]*l*r;})));
  check("AB-key ordered path scalar",ref,sum(A,a=>sum(B,b=>{
   let v=V.map(c=>C.includes(c)?un[2][c]*w(0,2,a,c)*w(1,2,b,c):0);
   v=V.map(x=>un[6][x]*sum(V,c=>v[c]*w(2,6,c,x)));
   v=V.map(y=>un[7][y]*sum(V,x=>v[x]*w(6,7,x,y)));
   const f=sum(D,d=>sum(V,y=>v[y]*w(7,3,y,d))*un[3][d]*P(0,a,d)*P(1,b,d));
   return f*un[0][a]*un[1][b]*w(0,1,a,b);})));
  let L=new Map(),T=new Map();
  for(const a of A)for(const b of B)for(const c of C)if(g[a][b]&&g[a][c]&&g[b][c])for(const u of adj(a))for(const v of adj(b))
   add(L,[u,v,c].join(),tri(a,b,c)*w(0,4,a,u)*w(1,5,b,v));
  for(const d of D)for(const u of adj(d))for(const v of adj(d))for(const y of adj(d))
   add(T,[u,v,y].join(),un[3][d]*un[4][u]*un[5][v]*un[7][y]*w(4,3,u,d)*w(5,3,v,d)*w(7,3,y,d));
  for(const cap of [0,2,4]){
   let val=0,G=new Map();for(const [key,f] of L){const[u,v,c]=key.split(",").map(Number);let yy=V.filter(y=>T.has([u,v,y].join()));let d=zz=>T.get([u,v,zz].join());
     if(yy.length<=cap)val+=f*sum(yy,y=>Q(c,y)*d(y));
     else{const uv=[u,v].join();if(!G.has(uv)){
       let row=V.map(x=>un[6][x]*sum(yy,y=>w(6,7,x,y)*d(y)));
       G.set(uv,V.map(c=>sum(V,x=>w(2,6,c,x)*row[x])));}
       val+=f*G.get(uv)[c];}}
   check("short-tags cap "+cap,ref,val);}
  for(const mid of [[],U,[0,2]]){
   const not=U.filter(x=>!mid.includes(x));
   for(const i of [0,1]){
    const lo=sumtri((a,b,c)=>sum(D,d=>un[3][d]*P(0,a,d,i===0?mid:U)*P(1,b,d,i===1?mid:U)*R(c,d)));
    const hi=sum(not,u=>un[4+i][u]*sumtri((a,b,c)=>w(i,4+i,i===0?a:b,u)*sum(D,d=>un[3][d]*w(4+i,3,u,d)*P(1-i,i===0?b:a,d)*R(c,d))));
    check("short pivot "+i,ref,lo+hi);}
   let left=new Map(),right=new Map();
   for(const a of A)for(const b of B)for(const c of C)if(g[a][b]&&g[a][c]&&g[b][c])for(const u of adj(a))for(const x of adj(c))
     add(left,[u,x,b].join(),tri(a,b,c)*w(0,4,a,u)*w(2,6,c,x));
   for(const d of D)for(const u of adj(d))for(const v of adj(d))for(const y of adj(d))if(mid.includes(y))for(const x of adj(y))
     add(right,[u,x,v].join(),un[3][d]*un[4][u]*un[5][v]*un[6][x]*un[7][y]*w(4,3,u,d)*w(5,3,v,d)*w(6,7,x,y)*w(7,3,y,d));
   const lowY=sum([...left],([k,f])=>{const [u,x,b]=k.split(",").map(Number);return f*sum(V,v=>w(1,5,b,v)*(right.get([u,x,v].join())||0));});
   const highY=longPinY(not);check("long Y one-cut",ref,lowY+highY);
   const lowX=U.filter(x=>x%2===0),hiX=U.filter(x=>x%2!==0);
   const ll=sumtri((a,b,c)=>sum(D,d=>un[3][d]*P(0,a,d)*P(1,b,d)*R(c,d,lowX,mid)));
   const hl=longPinX(hiX,mid);
   if(ll)parts[0]++;if(hl)parts[1]++;if(highY)parts[2]++;
   check("long X/Y split",ref,ll+hl+highY);
  }
 }
}
assert(nz&&parts.every(Boolean));console.log(JSON.stringify({comparisons:Object.values(chk).reduce((a,b)=>a+b,0),branches:chk,nonzeroRepeatedLabelFixtures:nz,nonzeroLongSplitBranches:parts}));
