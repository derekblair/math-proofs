
const A=[[[0,1],[1,2],[0,2],[0,3],[1,3],[0,4],[2,4],[3,5],[5,6],[4,6]],[[0,1],[1,2],[0,2],[0,3],[1,3],[0,4],[4,5],[2,5],[3,6],[4,6]],[[0,1],[1,2],[0,2],[0,3],[3,4],[1,4],[0,5],[3,5],[2,6],[5,6]]];
const N=4,U=[0,1,2,3];let seed=81;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
const sum=(xs,f)=>xs.reduce((s,x)=>s+f(x),0),prod=(xs,f)=>xs.reduce((s,x)=>s*f(x),1);
const key=(a,b)=>a*N+b;
const uniq=a=>Array.from(new Set(a));
const ids=(L,f,x=[])=>x.length===L?f(x):sum(U,i=>ids(L,f,x.concat(i)));
let pathChecks=0, apexChecks=0, activeSigned=0;
function transfer(chain,Q,NB,threshold){
 const L=chain.length,T=new Map(),B=new Set(Q);
 if(L===1) {for(const k of B)T.set(k,chain[0][Math.floor(k/N)][k%N]);return T;}
 const low=[];
 for(const k of B){
  const a=Math.floor(k/N),b=k%N;
  if(NB[a].length>threshold||NB[b].length>threshold){
   // Literal layered high row (transpose order for high right endpoint).
   const right=NB[a].length<=threshold, start=right?b:a,target=right?a:b;
   let z=U.map(x=>Number(x===start));
   for(let j=0;j<L;j++){const M=chain[right?L-1-j:j];z=U.map(y=>sum(U,x=>z[x]*(right?M[y][x]:M[x][y])));}
   T.set(k,z[target]);
  }else if(L===2)T.set(k,sum(NB[a],x=>chain[0][a][x]*chain[1][x][b]));
  else low.push(k);
 }
 if(low.length){
  const E=uniq(low.flatMap(k=>NB[Math.floor(k/N)].flatMap(x=>NB[k%N].map(y=>key(x,y)))));
  const R=transfer(chain.slice(1,-1),E,NB,threshold);
  for(const k of low){const a=Math.floor(k/N),b=k%N;T.set(k,sum(NB[a],x=>sum(NB[b],y=>chain[0][a][x]*R.get(key(x,y))*chain[L-1][y][b])));}
 }
 return T;
}
for(let test=0;test<15;test++){
 let S=U.map(()=>U.map(()=>0));for(let a of U)for(let b of U)if(a>b)S[a][b]=S[b][a]=test<8||rnd()%4!==0?1:0;
 const NB=S.map(row=>U.filter(x=>row[x]));
 const R=()=>S.map(row=>row.map(e=>e?((rnd()>>>12)%5)-2:0));
 for(let L=1;L<=6;L++){
  const C=Array.from({length:L},R), Q=Array.from({length:N*N},(_,x)=>x).filter(()=>rnd()%3!==0);
  for(let k=0;k<=N;k++){const T=transfer(C,Q,NB,k);for(const a of Q){
    const u=Math.floor(a/N),v=a%N;
    const expected=ids(L-1,x=>{const y=[u,...x,v];return C.reduce((s,M,j)=>s*M[y[j]][y[j+1]],1);});
    if(T.get(a)!==expected)throw Error(["path",L,k,a]);
   }pathChecks++;
  }
 }
 for(const E of A){
  const pat=Array.from({length:7},()=>[]),W=Array.from({length:7},()=>Array(7).fill(null));
  for(const [u,v] of E){pat[u].push(v);pat[v].push(u); W[u][v]=R();W[v][u]=U.map(a=>U.map(b=>W[u][v][b][a]));}
  const apex=pat.findIndex(xs=>xs.length===4);
  const hub=pat[apex], interior=[0,1,2,3,4,5,6].filter(x=>x!==apex&&!hub.includes(x));
  const full=ids(7,x=>prod(E,([u,v])=>W[u][v][x[u]][x[v]]));
  const arms=[], visited=new Set();
  const pair=(a,b)=>Math.min(a,b)+","+Math.max(a,b);
  for(const p of hub)for(const q of pat[p]){
   if(q===apex||visited.has(pair(p,q)))continue;
   let a=p,b=q,C=[W[a][b]];visited.add(pair(a,b));
   while(interior.includes(b)){const c=pat[b].find(x=>x!==a);C.push(W[b][c]);[a,b]=[b,c];visited.add(pair(a,b));}
   arms.push([hub.indexOf(p),hub.indexOf(b),C]);
  }
  for(let cap=0;cap<=3;cap++){
   const Q=uniq(U.filter(x=>NB[x].length<=cap).flatMap(x=>NB[x].flatMap(a=>NB[x].map(b=>key(a,b)))));
   const tables=arms.map(([, ,C])=>transfer(C,Q,NB,cap));
   let actual=0;
   for(const x of U){
    if(NB[x].length<=cap){
     actual+=ids(4,z=>NB[x].includes(z[0])&&NB[x].includes(z[1])&&NB[x].includes(z[2])&&NB[x].includes(z[3])?
      hub.reduce((s,r,i)=>s*W[apex][r][x][z[i]],1)*arms.reduce((s,[u,v],i)=>s*tables[i].get(key(z[u],z[v])),1):0);
    }else{
     actual+=ids(6,z=>{const y=[...z];y.splice(apex,0,x);return prod(E,([u,v])=>W[u][v][y[u]][y[v]]);});
    }
   }
   if(actual!==full)throw Error(["apex",test,cap,actual,full]);apexChecks++;if(full)activeSigned++;
  }
 }
}
if(pathChecks!==450||apexChecks!==180||!activeSigned)throw Error("control census");
console.log({pathChecks,apexChecks,activeSigned});
