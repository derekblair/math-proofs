/* Independent actual quartic replay of phantom port contraction. */
const ring=a=>a.map((x,i)=>[x,a[(i+1)%a.length]]);
const red=ring(Array.from({length:12},(_,i)=>i)),blue=[[0,5,8],[1,3,9,2,10],[4,6,11,7]].flatMap(ring);
const G=[...red,...blue],W=G.filter(([a,b])=>a>=5&&b>=5).map(([a,b])=>[a-5,b-5]);
const ports=[11,5,8,10,-1,10,9,-1,9,5,6,7].map(v=>v<0?-1:v-5);
const caps=[[0,3],[1,4],[7,10],[8,11]],patch=[[[2,5],[6,9]],[[2,6],[5,9]],[[2,9],[5,6]]];
function cycles(n,E){
 const A=Array.from({length:n},()=>[]);E.forEach(([a,b],k)=>{A[a].push([b,k]);A[b].push([a,k]);});
 const S=new Set();function dfs(x,v,m){if(v===(1<<n)-1){for(const [u,j]of A[x])if(!u)S.add(m|(1<<j));}
 else for(const [u,j]of A[x])if(!(v>>u&1))dfs(u,v|(1<<u),m|(1<<j));}dfs(0,1,0);return S;
}
let realRows=0,zeroRows=0,totalRows=0,decomps=0;
for(let l=0;l<3;l++)for(let r=0;r<3;r++)for(let q=0;q<3;q++){
 const perm=x=>x<3?(x+l)%3:x>=9?9+(x-9+r)%3:x;
 const C=[...caps,...patch[q]].map(([x,y])=>[perm(x),perm(y)]),a=C.findIndex(e=>e.includes(4)),b=C.findIndex(e=>e.includes(7));
 const len=q===2?3:5;
 if(a===b){zeroRows+=len;continue;}
 const R=[],map=[];
 for(let j=0;j<6;j++)if(j!==a&&j!==b){map[j]=R.length;R.push(C[j].map(i=>ports[i]));}
 map[a]=map[b]=R.length;
 R.push([ports[C[a].find(v=>v!==4)],ports[C[b].find(v=>v!==7)]]);
 if(R.some(([x,y])=>x===y)){zeroRows+=len;continue;}
 const E=[...W,...R],mask=(1<<E.length)-1,S=cycles(7,E),D=[...S].filter(m=>m&1&&S.has(mask^m));
 decomps+=D.length;realRows+=len;
 for(let j=1;j<=len;j++){
  const z=D.filter(m=>((m>>(W.length+map[0]))&1)===((m>>(W.length+map[j]))&1)).length;
  if(z%2)throw Error("contracted row parity");
 }
 if(map[a]!==map[b]||D.length%2)throw Error("same effective cap total parity");
 totalRows++;
}
const all=cycles(12,G),protectedCount=[...all].filter(x=>(x&1)&&(x>>3&1)).length;
if(realRows+zeroRows!==117||protectedCount<2)throw Error("phantom replay");
console.log(JSON.stringify({n:12,realRows,zeroRows,totalRows,decomps,hamiltonCycles:all.size,protectedCount}));