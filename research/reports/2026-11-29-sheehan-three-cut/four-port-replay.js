
const M4=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
const pair=(a,b)=>a<b?a*10+b:b*10+a;
const matchKey=q=>q.map(([a,b])=>pair(a,b)).sort((a,b)=>a-b).join();
const idx=new Map(M4.map((x,i)=>[matchKey(x),i]));
function cubicSignature(n,edges){
 const ac=Array.from({length:4},()=>Array(4).fill(0)),bc=[0,0,0];
 for(let b=0;b<1<<edges.length;b++){
  const A=Array.from({length:n},()=>[]);
  for(let i=0;i<edges.length;i++)if(b>>i&1){const [u,v]=edges[i];A[u].push(v);A[v].push(u);}
  if(A.some((a,i)=>i<4?(a.length!==1&&a.length!==2):a.length!==2))continue;
  let C=[];
  const seen=new Set;
  for(let i=0;i<n;i++)if(!seen.has(i)){
   const P=[i],V=[];seen.add(i);
   while(P.length){const u=P.pop();V.push(u);for(const v of A[u])if(!seen.has(v)){seen.add(v);P.push(v);}}
   C.push(V.filter(u=>A[u].length===1));
  }
  if(C.length===1&&C[0].length===2){
    const [x,y]=C[0];ac[x][y]++;ac[y][x]++;
  }
  if(C.length===2&&C.every(c=>c.length===2))bc[idx.get(matchKey(C))]++;
 }
 for(const [i,P] of M4.entries())for(const [a,b] of P)if(ac[a][b]%2!==(bc[(i+1)%3]+bc[(i+2)%3])%2)throw Error("signature mismatch");
 return {ac,bc,bits:bc.map(x=>x%2).join("")};
}
function search(){
 const reports=new Map;let graphs=0;
 function consider(n,es){
   const a=Array.from({length:n},()=>[]);
   for(const [u,v] of es){a[u].push(v);a[v].push(u);}
   if(!a.every((q,i)=>q.length===(i<4?2:3)))return;
   const Q=[0],seen=new Set(Q);
   while(Q.length)for(const v of a[Q.pop()])if(!seen.has(v)){seen.add(v);Q.push(v);}
   if(seen.size!==n)return;
   const c=cubicSignature(n,es);graphs++;
   if(!reports.has(c.bits))reports.set(c.bits,{n,es,signature:c});
 }
 for(const n of [4,6]){
   const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
   for(let x=0;x<1<<E.length;x++)consider(n,E.filter((_,i)=>!!(x>>i&1)));
 }
 let seed=9365439;
 for(let n of [8,10,12])for(let t=0;t<25000&&reports.size<8;t++){
   const Q=[];for(let i=0;i<n;i++)for(let d=0;d<(i<4?2:3);d++)Q.push(i);
   for(let j=Q.length-1;j>0;j--){seed=(Math.imul(1664525,seed)+1013904223)>>>0;let i=Math.floor(seed/2**32*(j+1));[Q[i],Q[j]]=[Q[j],Q[i]];}
   const E=[],S=new Set;let ok=true;
   for(let i=0;i<Q.length;i+=2){let a=Q[i],b=Q[i+1],c=pair(a,b);if(a===b||S.has(c)){ok=false;break;}S.add(c);E.push([Math.min(a,b),Math.max(a,b)]);}
   if(ok)consider(n,E);
 }
 return {graphs,witnesses:[...reports].sort()};
}

console.log(JSON.stringify(search(),null,2));
