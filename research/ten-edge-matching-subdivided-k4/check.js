const fixtures=[[[0,1],[1,2],[0,2],[0,3],[1,3],[2,4],[4,5],[5,6],[6,7],[3,7]],[[0,1],[1,2],[2,3],[0,3],[0,4],[2,4],[1,5],[5,6],[6,7],[3,7]],[[0,1],[1,2],[2,3],[0,3],[0,4],[4,5],[2,5],[1,6],[6,7],[3,7]]];
const N=4, U=[0,1,2,3], S=U.map(i=>U.map(j=>i!==j));
let seed=524;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const sum=(a,f)=>a.reduce((s,x)=>s+f(x),0),prod=(a,f)=>a.reduce((s,x)=>s*f(x),1);
const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
function ax(V,D,f,x={}){if(!V.length)return f(x);const [a,...z]=V;return sum(D[a],b=>ax(z,D,f,{...x,[a]:b}));}
const trans=(A)=>U.map(a=>U.map(b=>A[b][a]));
const mm=(A,B)=>U.map(a=>U.map(b=>sum(U,t=>A[a][t]*B[t][b])));
const logs={}; let nonzero=0;
for(const edges of fixtures)for(let tt=0;tt<6;tt++){
 const V=Array.from({length:8},(_,i)=>i);
 const adj=V.map(()=>[]), W=V.map(()=>Array(8));
 const u=V.map(()=>U.map(()=>((rnd()>>>13)%5)-2));
 for(const [a,b] of edges){adj[a].push(b);adj[b].push(a);
 W[a][b]=U.map(i=>U.map(j=>S[i][j]?((rnd()>>>13)%5)-2:0));W[b][a]=trans(W[a][b]);}
 const H=V.filter(v=>adj[v].length===3), seen=new Set(), B=V.map(()=>Array(8));
 for(const a of H)for(const p of adj[a]){
 const key=(x,y)=>[Math.min(x,y),Math.max(x,y)].join();
 if(seen.has(key(a,p)))continue;
 let x=a,y=p,T=W[x][y];seen.add(key(x,y));
 while(!H.includes(y)){const z=adj[y].find(v=>v!==x);
 const T2=U.map(i=>U.map(j=>u[y][i]*W[y][z][i][j]));T=mm(T,T2);[x,y]=[y,z];seen.add(key(x,y));}
 B[a][y]=T;B[y][a]=trans(T);
 }
 if(seen.size!==10)throw Error("edges");
 for(let m=0;m<16;m++){
 const low=H.filter((v,i)=>!(m>>i&1)), hi=H.filter(v=>!low.includes(v)); 
 const dom=V.map(v=>low.includes(v)?[0,1]:hi.includes(v)?[2,3]:U);
 const literal=ax(V,dom,x=>prod(edges,([a,b])=>W[a][b][x[a]][x[b]])*prod(V,a=>u[a][x[a]]));
 const fld=x=>prod(pairs(H),([a,b])=>B[a][b][x[a]][x[b]])*prod(H,a=>u[a][x[a]]);
 function check(kind,actual){if(actual!==literal)throw Error([kind,m,actual,literal]);logs[kind]=(logs[kind]||0)+1;if(literal)nonzero++;}
 const pin=pairs(low).find(([a,b])=>adj[a].includes(b));
 if(pin){
  const [x,y]=pin,Q=H.filter(v=>!pin.includes(v));
  const z=ax(pin,dom,B0=>{
   if(!S[B0[x]][B0[y]])return 0;
   const d=[...dom];
   for(const v of Q)for(const a of pin)if(adj[a].includes(v))d[v]=d[v].filter(b=>S[B0[a]][b]);
   return ax(Q,d,fld,B0);
  });check("pinned",z);
 }else if(!low.length)check("dense",ax(H,dom,fld));
 else if(low.length===1){
  const a=low[0], val=ax(hi,dom,x=>prod(pairs(hi),([b,c])=>B[b][c][x[b]][x[c]])*prod(hi,b=>u[b][x[b]])*
   ax([a],dom,y=>u[a][y[a]]*prod(hi,b=>(!adj[a].includes(b)||S[y[a]][x[b]])?B[a][b][y[a]][x[b]]:0)));
  check("oneTiny",val);
  check("oneMedium",ax(H,dom,fld));
 }else{
  if(low.length!==2)throw Error("not matching");
  const [a,b]=low,[x,y]=hi;
  const rows=v=>{
   const R={};
   for(const p of dom[v])for(const h of dom[x])for(const j of dom[y])if(S[p][h]&&S[p][j]){
    const k=h+","+j;(R[k]??=[]).push([p,u[v][p]*B[v][x][p][h]*B[v][y][p][j]]);
   }
   return R;
  };
  const P=rows(a),Q=rows(b);
  for(const cap of [1,4]){
   let tot=0;
   for(const [k,L] of Object.entries(P)){
    const R=Q[k];if(!R)continue;
    const [p,q]=k.split(",").map(Number);
    const keyWeight=B[x][y][p][q]*u[x][p]*u[y][q];
    if(Math.min(L.length,R.length)<=cap)tot+=keyWeight*sum(L,([s,w])=>sum(R,([t,v])=>w*v*B[a][b][s][t]));
    else{
     const P0=Object.fromEntries(L),Q0=Object.fromEntries(R);
     tot+=keyWeight*sum(U,s=>sum(U,t=>(P0[s]??0)*(Q0[t]??0)*B[a][b][s][t]));
    }
   }
   check(cap===1?"twoHeavy":"twoLight",tot);
  }
 }
 }
}
if(Object.values(logs).reduce((a,b)=>a+b,0)<288||!nonzero)throw Error("missing coverage");
if(25*17!==425||2*216+80-87!==425||2*216+87-94!==425||2*216-(2*216-397)/5!==425)throw Error("exponent budget");
console.log({logs,nonzero});

