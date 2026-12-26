const n=4,U=[0,1,2,3],rnd=(()=>{let s=17381;return()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s;}})();
const sum=(xs,f)=>xs.reduce((z,x)=>z+f(x),0),prod=(xs,f)=>xs.reduce((z,x)=>z*f(x),1);
function rec(V,D,f,x={}){if(!V.length)return f(x);const [a,...r]=V;return sum(D[a],y=>rec(r,D,f,{...x,[a]:y}));}
const tr=A=>U.map(i=>U.map(j=>A[j][i])), mul=(A,B)=>U.map(i=>U.map(j=>sum(U,k=>A[i][k]*B[k][j])));
const logs={}, nz={};let cyc=0;
for(const [l1,l2] of [[2,5],[3,5],[2,7],[4,5]])for(let tt=0;tt<3;tt++){
 let k=4;
 const P=[0,...Array.from({length:l1-1},()=>k++),1], Q=[0,...Array.from({length:l2-1},()=>k++),2];
 const V=Array.from({length:k},(_,i)=>i);
 const arc=p=>p.slice(1).map((b,i)=>[p[i],b]);const E=[[0,3],[1,2],[1,3],[2,3],...arc(P),...arc(Q)];
 const W=V.map(()=>[]), un=V.map(()=>U.map(()=>((rnd()>>>9)%5)-2));
 for(const [a,b] of E){W[a][b]=U.map(i=>U.map(j=>i===j?0:((rnd()>>>9)%5)-2));W[b][a]=tr(W[a][b]);}
 const fold=path=>arc(path).reduce((A,[x,y],i)=>i?mul(A,U.map(i=>U.map(j=>un[x][i]*W[x][y][i][j]))):W[x][y],null);
 const C1=fold(P),C2=fold(Q);
 const raw=(arm)=>U.map(s=>U.map(t=>{
  const D=V.map(()=>U);
  return rec(arm.slice(1,-1),D,x=>{
   const y={...x,[arm[0]]:s,[arm.at(-1)]:t};
   return prod(arc(arm),([u,v])=>W[u][v][y[u]][y[v]])*prod(arm.slice(1,-1),u=>un[u][y[u]]);
  });
 }));
 const B1=raw(P), B2=raw(Q);
 const F=(a,b,x,y)=>a===0&&b===1?C1[x][y]:a===0&&b===2?C2[x][y]:a===1&&b===0?C1[y][x]:a===2&&b===0?C2[y][x]:W[a][b][x][y];
 let cycle=P.concat([2],Q.slice(1,-1).reverse()); // a -> ... -> b -> c -> ... -> a
 function cv(D,hs){
  if(hs.size){
   const i=cycle.findIndex(v=>hs.has(v));const order=cycle.slice(i).concat(cycle.slice(0,i)),a=order[0];
   return sum(D[a],s=>{
    let row=U.map(x=>x===s?un[a][s]:0);
    for(let j=1;j<order.length;j++){
     const b=order[j-1],c=order[j];
     row=U.map(y=>D[c].includes(y)?sum(U,x=>row[x]*W[b][c][x][y])*un[c][y]:0);
    }
    return sum(U,x=>row[x]*W[order.at(-1)][a][x][s]);
   });
  }
  const q=Math.floor(cycle.length/2);
  const A=cycle.slice(0,q+1), B=cycle.slice(q).concat([cycle[0]]),end=A.at(-1);
  const L=new Map(), R=new Map();
  function arcSum(p,left,T){
   rec(p,D,x=>{
    const key=x[0]+","+x[end],z=prod(arc(p),([a,b])=>W[a][b][x[a]][x[b]])*
          prod(p.filter(v=>left||v!==0&&v!==end),v=>un[v][x[v]]);
    T.set(key,(T.get(key)??0)+z);return 0;
   });
  }
  arcSum(A,true,L);arcSum(B,false,R);
  return sum([...L.keys()],k=>L.get(k)*(R.get(k)??0));
 }
 for(let m=0;m<16;m++)for(let s=0;s<4;s++){
 const high=i=>!!(m>>i&1), tiny=i=>!(s>>(i-1)&1);
 const D=V.map(i=>i>=4?U:high(i)?[2,3]:i===1||i===2?(tiny(i)?[0]:[0,1]):[0,1]);
 const literal=rec([0,1,2,3],D,x=>prod(E.slice(0,4),([a,b])=>W[a][b][x[a]][x[b]])*prod([0,1,2,3],i=>un[i][x[i]])*B1[x[0]][x[1]]*B2[x[0]][x[2]]);
 const HH=[0,1,2,3], e=HH.flatMap((a,i)=>HH.slice(i+1).map(b=>[a,b]));
 const full=x=>prod(e,([a,b])=>F(a,b,x[a],x[b]))*prod(HH,i=>un[i][x[i]]);
 function verify(name,actual){if(actual!==literal)throw Error([name,l1,l2,m,s,actual,literal]);logs[name]=(logs[name]||0)+1;if(actual)nz[name]=(nz[name]||0)+1;}
 const meta=(a,b)=>rec([a,b],D,x=>x[a]===x[b]?0:rec(HH.filter(i=>i!==a&&i!==b),D,full,x));
 if(!high(3))verify("lowD",rec([3],D,x=>{
  const Z=D.slice();for(const r of [0,1,2])Z[r]=D[r].filter(y=>y!==x[3]);
  return rec([0,1,2],Z,full,x);
 }));
 else{
 const lows=[0,1,2].filter(i=>!high(i));
 if(lows.length<=1||lows.length===2&&!lows.includes(0)){
  const pin=lows.length===2?[1,2]:[lows[0]??0,3];
  verify("metaPrimary",meta(...pin));
 }else if(lows.length===2){
  const b=lows.find(i=>i!==0),c=b===1?2:1;
  if(!tiny(b))verify("twoPromote",meta(0,3));
  else for(const cap of [0,3]){
   let tot=0;
   for(const j of D[c])for(const d of D[3]){
    const h=un[c][j]*un[3][d]*F(c,3,j,d);
    const A=D[0].filter(x=>x!==d).map(a=>[a,un[0][a]*F(0,3,a,d)*F(0,c,a,j)]);
    const B=D[b].filter(x=>x!==d&&x!==j).map(y=>[y,un[b][y]*F(b,3,y,d)*F(b,c,y,j)]);
    if(B.length<=cap)tot+=h*sum(A,([a,z])=>sum(B,([b0,w])=>z*w*F(0,b,a,b0)));
    else{
     const path=b===1?P:Q, id0=Object.fromEntries(A),id1=Object.fromEntries(B);
     let row=U.map(x=>id0[x]??0);
     for(let g=1;g<path.length;g++){const [u,v]=[path[g-1],path[g]];
      row=U.map(y=>sum(U,x=>row[x]*W[u][v][x][y])*(g+1<path.length?un[v][y]:1));}
     tot+=h*sum(U,x=>row[x]*(id1[x]??0));
    }
   }
   verify(cap?"twoKeyLight":"twoKeyHeavy",tot);
  }
 }else if(!tiny(1)&&!tiny(2))verify("threePromote",meta(0,3));
 else{
  const t=tiny(1)?1:2, other=t===1?2:1;
  verify("threeTuples",rec([t,other,3],D,y=>y[t]===y[other]||y[t]===y[3]||y[other]===y[3]?0:rec([0],D,x=>x[0]!==x[3]?full(x):0,y)));
  for(const hs of [new Set(),new Set([1]),new Set([4])]){
   const z=sum(D[3],d=>{
    const WD=un.map((row,i)=>i<3?row.map((x,y)=>x*W[i][3][y][d]):row);
    const saved=[un[0],un[1],un[2]];
    for(let j=0;j<3;j++)un[j]=WD[j];
    const val=cv(D,hs);
    for(let j=0;j<3;j++)un[j]=saved[j];
    return un[3][d]*val;
   });
   verify(hs.size?"threeCyclePinned":"threeCycleMeet",z);cyc++;
  }
 }
 }
 }
}
if(2826**2>=1997*4000 || 2000*7-(2000-1977)>1997*7 || 1800+1000-803!==1997)throw Error("budgets");
if(Object.values(logs).reduce((a,b)=>a+b,0)!==924||Object.values(nz).reduce((a,b)=>a+b,0)!==192||cyc!==108||Object.keys(nz).length!==9)throw Error("coverage changed");
console.log({logs,nz,cyc});
