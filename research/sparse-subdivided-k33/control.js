"use strict";
const E=[[0,2],[0,3],[1,2],[1,3],[4,2],[4,3],[0,5],[1,5],[4,6],[6,5]], X=4,Y=5,Z=6;
let seed=382483127;const draw=d=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)>>>8)%d;
const n=5;
const each=(ds,f,a=[])=>{if(a.length===ds.length)f(a);else for(const x of ds[a.length])each(ds,f,a.concat(x));};
const range=Array.from({length:n},(_,i)=>i);
function controls(){
let checked=0, nonzero=0, restricted=0, cancellation=0;
for(let rep=0;rep<192;rep++){
 const A=Array.from({length:n},()=>Array(n).fill(false));
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)A[a][b]=A[b][a]=!!draw(5);
 const w=E.map(()=>range.map(a=>range.map(b=>A[a][b]?BigInt(draw(13)-6):0n)));
 const d=Array.from({length:7},()=>range.filter(()=>!!draw(7)));
 const L=Array.from({length:7},()=>range.map(()=>BigInt(draw(8)-3)));
 const zHi=d[Z].filter(()=>!!draw(2)), zLo=d[Z].filter(z=>!zHi.includes(z));
 const p=(x,y,zs)=>zs.reduce((s,z)=>s+L[Z][z]*w[8][x][z]*w[9][z][y],0n);
 function literal(zs){
  let sum=0n; each(d.slice(0,6).concat([zs]),a=>{
   let q=1n; for(let i=0;i<7;i++)q*=L[i][a[i]];
   for(let j=0;j<10;j++){const [u,v]=E[j];q*=w[j][a[u]][a[v]];} sum+=q;
  }); return sum;
 }
 function pinOrd(zs){
  let ans=0n;
  each([d[0],d[2]],([u,j])=>{
   if(!A[u][j])return;
   each([d[1],d[3],d[X],d[Y]],([v,k,x,y])=>{
    if(!A[v][j]||!A[u][k]||!A[x][j]||!A[u][y])return;
    ans+=L[0][u]*L[1][v]*L[2][j]*L[3][k]*L[X][x]*L[Y][y]
     *w[0][u][j]*w[1][u][k]*w[2][v][j]*w[3][v][k]*w[4][x][j]*w[5][x][k]*w[6][u][y]*w[7][v][y]*p(x,y,zs);
   });
  });
  return ans;
 }
 function star(zs){
  let ans=0n;
  each([d[0],d[1],d[X]],([u,v,x])=>{
   let tJ=0n,tK=0n,tY=0n;
   for(let j of d[2])tJ+=L[2][j]*w[0][u][j]*w[2][v][j]*w[4][x][j];
   for(let k of d[3])tK+=L[3][k]*w[1][u][k]*w[3][v][k]*w[5][x][k];
   for(let y of d[Y])tY+=L[Y][y]*w[6][u][y]*w[7][v][y]*p(x,y,zs);
   ans+=L[0][u]*L[1][v]*L[X][x]*tJ*tK*tY;
  });
  return ans;
 }
 function pinZ(zs, diag){
  let ans=0n;
  if(!diag)each([d[X],zs,d[Y]],([x,z,y])=>{
   if(!A[x][z]||!A[z][y])return;
   each([d[0],d[1],d[2],d[3]],([u,v,j,k])=>{
    if(!A[x][j]||!A[x][k]||!A[u][y]||!A[v][y])return;
    ans+=L[0][u]*L[1][v]*L[2][j]*L[3][k]*L[X][x]*L[Y][y]*L[Z][z]*w[8][x][z]*w[9][z][y]*
      w[0][u][j]*w[1][u][k]*w[2][v][j]*w[3][v][k]*w[4][x][j]*w[5][x][k]*w[6][u][y]*w[7][v][y];
   });
  }); else for(let z of zs)each([d[0],d[1],d[2],d[3]],([u,v,j,k])=>{
   let a=0n,b=0n;
   for(let x of d[X])a+=L[X][x]*w[4][x][j]*w[5][x][k]*w[8][x][z];
   for(let y of d[Y])b+=L[Y][y]*w[6][u][y]*w[7][v][y]*w[9][z][y];
   ans+=L[Z][z]*L[0][u]*L[1][v]*L[2][j]*L[3][k]*a*b*w[0][u][j]*w[1][u][k]*w[2][v][j]*w[3][v][k];
  });
  return ans;
 }
 function wanted(zs,pinned,direct){
  const R=new Map(), B=new Map(); let ans=0n;
  if(!direct)each([d[0],d[1],zs],([u,v,z])=>{
   let sum=0n;for(let y of d[Y])sum+=L[Y][y]*w[6][u][y]*w[7][v][y]*w[9][z][y];
   R.set([u,v,z].join(),sum);
  });
  const lookup=(u,v,x)=>{
   const key=[u,v,x].join();if(B.has(key))return B.get(key);
   let sum=0n;
   if(direct)for(let y of d[Y])sum+=L[Y][y]*w[6][u][y]*w[7][v][y]*p(x,y,zs);
   else for(let z of zs)if(A[x][z])sum+=R.get([u,v,z].join())*L[Z][z]*w[8][x][z];
   B.set(key,sum);return sum;
  };
  if(pinned)each([d[X],d[2]],([x,j])=>{
   if(!A[x][j])return;
   each([d[0],d[1],d[3]],([u,v,k])=>{
    if(!A[u][j]||!A[v][j]||!A[x][k])return;
    ans+=lookup(u,v,x)*L[X][x]*L[2][j]*L[0][u]*L[1][v]*L[3][k]*w[4][x][j]*w[0][u][j]*w[2][v][j]
      *w[1][u][k]*w[3][v][k]*w[5][x][k];
   });
  });else each([d[X],d[0],d[1]],([x,u,v])=>{
   let a=0n,b=0n;
   for(let j of d[2])a+=L[2][j]*w[0][u][j]*w[2][v][j]*w[4][x][j];
   for(let k of d[3])b+=L[3][k]*w[1][u][k]*w[3][v][k]*w[5][x][k];
   ans+=lookup(u,v,x)*L[X][x]*L[0][u]*L[1][v]*a*b;
  });
  return ans;
 }
 for(const zs of [d[Z],zLo,zHi]){
  const ref=literal(zs);
  for(const t of [pinOrd(zs),star(zs),pinZ(zs,false),pinZ(zs,true),wanted(zs,false,false),wanted(zs,true,false),wanted(zs,false,true)]){
   checked++; nonzero+=Number(ref!==0n);if(t!==ref)throw Error([rep,zs,t,ref].join(";"));
  }
 }
 for(let x of d[X])for(let y of d[Y])if(p(x,y,d[Z])===0n&&d[Z].some(z=>p(x,y,[z])!==0n))cancellation++;
 const ref=literal(d[Z]);if(ref!==pinZ(zLo,false)+wanted(zHi,true,false)||ref!==pinZ(zLo,false)+pinZ(zHi,true))throw Error("mixed");
 restricted+=2;
}
return {checked,nonzero,restricted,cancellation};
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
const F=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const d=gcd(a<0n?-a:a,b);return[a/d,b/d]};
const add=([a,b],[c,d])=>F(a*d+c*b,b*d),mul=([a,b],[c,d])=>F(a*c,b*d),div=([a,b],[c,d])=>F(a*d,b*c);
const sub=(a,[c,d])=>add(a,[-c,d]),lt=([a,b],[c,d])=>a*d<c*b;
const D=s=>F(s.replace(".",""),10**(s.split(".")[1]?.length||0));
const W=(a,b,c)=>{[a,b,c]=[a,b,c].sort((x,y)=>lt(x,y)?1:lt(y,x)?-1:0);const A=mul(a,b),B=mul(a,c),C=mul(b,c),T=add(add(A,B),C);return lt(A,mul(c,add(a,b)))?div(mul(T,T),mul(F(4),mul(A,c))):add(a,b);};
function arithmetic(){
const one=F(1),two=F(2),a=D('.444'),h=sub(one,a),H=mul(two,h),om=F(9,4),Q=F(25,8), charges=[];
const rec=(s,b)=>charges.push([s,b]);
rec("actual-opposite",add(one,mul(om,a)));
for(const [g,t,e] of [[H,D(".249"),D(".75")],[D("1.13"),D(".265"),D(".73")]]){
 rec("whole-high-light",add(one,add(t,e)));rec("whole-high-heavy",W(g,sub(one,t),e));rec("whole-high-ordinary",W(g,e,h));
}
for(const [h2,b] of [[D(".557"),D(".115")],[D(".557"),D(".25")],[D(".565"),D(".25")],[D(".565"),D(".27")]]){
 rec("promoted-middle-product",W(mul(two,h2),sub(one,b),add(D(".002"),mul(om,b))));rec("promoted-middle-finish",sub(add(one,mul(two,h2)),b));if(lt(h2,mul(two,b)))throw Error("not flat");
}
rec("promoted-tiny-low",add(D("1.74"),mul(om,D(".115"))));
rec("promoted-tiny-high",add(D(".26"),W(D("1.112"),D(".557"),D(".557"))));
rec("mixed-tiny-R",W(H,D(".7"),D(".565")));
for(const [q,b0,c] of [[D(".443"),D(".113"),D(".25")],[D(".435"),D(".128"),D(".43")]]){
 rec("mixed-tiny-low",add(D("1.3"),W(h,b0,b0)));rec("mixed-tiny-dot",add(add(one,mul(two,q)),b0));rec("mixed-tiny-finish",add(one,W(q,q,b0)));
 for(const b of [b0,D(".25")]){
  rec("mixed-medium-product",W(H,sub(one,b),add(D(".002"),W(c,b,b))));rec("mixed-medium-finish",sub(add(one,H),b));
 }
}
rec("mixed-high-y",W(H,D(".57"),D(".872")));
let max=F(0);for(const [s,x] of charges){if(lt(D("1.999"),x))throw Error(s);if(lt(max,x))max=x;}
return {charges:charges.length,max:max.map(String).join("/")};
}
function quotients(){
 let proper=0,loops=0,max=0,total=0;const per={};
 function go(a,k){if(a.length!==7){for(let q=0;q<=k;q++)go(a.concat(q),Math.max(k,q+1));return;}
  total++;const es=E.map(([u,v])=>[Math.min(a[u],a[v]),Math.max(a[u],a[v])]);
  if(es.some(([x,y])=>x===y)){loops++;return;}if(k===7)return;
  proper++;const count=new Set(es.map(x=>x.join())).size;max=Math.max(count,max);per[count]=(per[count]||0)+1;
 }
 go([],0);if(total!==877||max!==9||proper+loops+1!==total)throw Error("quotients");
 return {total,proper,loops,max,per};
}
console.log(JSON.stringify({checks:controls(),arithmetic:arithmetic(),quotients:quotients()}));
