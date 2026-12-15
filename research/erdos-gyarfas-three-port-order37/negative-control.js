const printResult = value => console.log(JSON.stringify(value));
const N=37,ports=[24,26,28],E=[[0,1],[0,6],[1,2],[1,7],[2,3],[2,8],[3,4],[3,9],[4,5],[4,10],[5,0],[5,11],[6,12],[6,13],[7,14],[7,15],[8,16],[8,17],[9,18],[9,19],[10,20],[10,21],[11,22],[11,23],[12,15],[14,17],[16,19],[18,21],[20,23],[22,13],[14,24],[15,25],[18,26],[19,27],[22,28],[23,29],[12,30],[13,31],[16,32],[17,33],[20,34],[21,35],[30,27],[30,36],[31,26],[31,27],[32,29],[32,36],[33,28],[33,29],[34,25],[34,36],[35,24],[35,25]];
const A=Array.from({length:N},()=>[]);
for(let [a,b] of E){if(a===b||A[a].includes(b))throw [a,b];A[a].push(b);A[b].push(a);}
const col=new Int8Array(N);col.fill(-1);let Q=[0];col[0]=0;
for(let u of Q)for(let v of A[u]){
 if(col[v]===-1){col[v]=1-col[u];Q.push(v);}
 if(col[v]===col[u])throw [u,v];
}
if(Q.length!==N||ports.some(p=>col[p]!==col[ports[0]]))throw "color";
for(let i=0;i<N;i++)if(A[i].length!==(ports.includes(i)?2:3))throw i;
const dist=new Int8Array(N);dist.fill(-1);let B=[0,1,2,3,4,5];for(let i of B)dist[i]=0;
for(let u of B)for(let v of A[u])if(dist[v]===-1){dist[v]=dist[u]+1;B.push(v);}
if(ports.some(x=>dist[x]!==3))throw dist;
for(let k of [4,8])for(let x=0;x<N;x++){
 const seen=new Set([x]);
 function walk(u,n){
  if(n===k)return A[u].includes(x);
  for(let v of A[u])if(v>x&&!seen.has(v)){seen.add(v);if(walk(v,n+1))return true;seen.delete(v);}
  return false;
 }
 if(walk(x,1))throw [k,x];
}
const Y=[0,1,2,3,4,5,11,22,28,33,17,14,7,15,12,6];
if(new Set(Y).size!==16||Y.some((u,i)=>!A[u].includes(Y[(i+1)%16])))throw Y;
const C=A.map(r=>r.slice());C.push(ports.slice());for(let p of ports)C[p].push(N);
let tested=0;
for(let a=0;a<C.length;a++)for(let b=a+1;b<C.length;b++){
 const w=[0,1,2].find(x=>x!==a&&x!==b),B=[w],S=new Set(B);
 for(let u of B)for(let v of C[u])if(v!==a&&v!==b&&!S.has(v)){S.add(v);B.push(v);}
 if(B.length!==C.length-2)throw [a,b];tested++;
}
printResult({order:N,edges:E.length,ports,portDistances:ports.map(p=>dist[p]),C16:Y,apex3connDeletionPairs:tested});
