const printResult = value => console.log(JSON.stringify(value));

function choose(A,k,start=0,V=[],out=[]){
 if(!k){out.push(V.slice());return out;}
 for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}return out;
}
const N=35, lengths=[3,7];
const bits=Array.from({length:N},(_,i)=>1n<<BigInt(i)); let seedCount=0,totalNodes=0,oracle=0,W=null,by=[],halt=false;
const cap=200000;
function arm(t,pt,pt3){
 const G=Array.from({length:N},()=>[]), E=[],deg=[];
 function safe(u,v){
  oracle++;
  function find(a,d,U){
   if(a===v)return lengths.includes(d);
   if(d===lengths.at(-1))return false;
   for(let b of G[a])if(!(U&bits[b]))if(find(b,d+1,U|bits[b]))return true;
   return false;
  }
  return !find(u,0,bits[u]);
 }
 function append(u,v){if(G[u].includes(v)||!safe(u,v))return false;G[u].push(v);G[v].push(u);E.push([u,v]);return true;}
 function pop(u,v){G[u].pop();G[v].pop();E.pop();}
 for(let i=0;i<6;i++)if(!append(i,(i+1)%6)||!append(i,6+i))return {seed:false,nodes:0};
 if(!append(6,9))return {seed:false,nodes:0};
 let next=12, B=Array.from({length:6},(_,i)=>Array.from({length:i%3===0?1:2},()=>next++));
 let plus=B.filter((_,i)=>i%2===0).flat(), minus=B.filter((_,i)=>i%2===1).flat();
 for(let i=0;i<6;i++)for(let u of B[i])if(!append(i+6,u))return {seed:false,nodes:0};
 for(let i of [1,4])for(let k=0;k<2;k++)if(!append(B[i][k],B[i+1][k]))return {seed:false,nodes:0};
 const l3plus=[],l3minus=[],l4minus=[], marks=new Set(pt.map(i=>plus[i]));
 function fill(V,L){for(let v of V){let d=marks.has(v)?2:3;while(G[v].length<d){let z=next++;L.push(z);if(!append(v,z))throw "tree addition";}}}
 fill(minus,l3plus);fill(plus,l3minus);
 if(l3plus.length!==6||l3minus.length!==6-t)throw {t,l3plus,l3minus};
 for(let k=0;k<t;k++)l4minus.push(next++);
 const x=next++;
 if(next!==N||!marks.has(plus[0])||!append(l3minus[0],x))throw {t,next};
 // The two plus L3 children of the ear-root-3 L2 child are positions 2,3.
 for(let z of pt3)marks.add(l3plus[2+z]);
 const P=[...l3plus,x], R=[...l3minus,...l4minus]; let local=0;
 const rem=P.map(v=>(marks.has(v)?2:3)-G[v].length);
 const needs=R.map(v=>3-G[v].length);
 function go(r,need,start){
  local++;totalNodes++;
  if(totalNodes>=cap){halt=true;return true;}
  if(r===R.length){
   if(rem.some(z=>z!==0))throw rem;
   W={t,pt,pt3,E:E.slice()};return true;
  }
  if(need===0){if(r+1===R.length)return go(r+1,0,0);return go(r+1,needs[r+1],0);}
  if(P.length-start<need)return false;
  for(let i=start;i<P.length&&!halt;i++){
   if(rem[i]===0||!append(R[r],P[i]))continue;
   rem[i]--;if(go(r,need-1,i+1))return true;rem[i]++;pop(R[r],P[i]);
  }
  return false;
 }
 go(0,needs[0],0);
 return {seed:true,nodes:local};
}
row: for(let t=1;t<=3;t++){
 let br={t,seeds:0,rejectedSeed:0,nodes:0};
 for(let rest of choose([1,2,3,4],t-1))for(let b of choose([0,1],3-t)){
  const a=[0,...rest];seedCount++;let r=arm(t,a,b);br.seeds++;br.rejectedSeed+=!r.seed;br.nodes+=r.nodes;
  if(halt||W){by.push(br);break row;}
 }
 by.push(br);
}
if(halt||W||seedCount!==15)throw {halt,W,seedCount,totalNodes,oracle,by};
printResult({halt,W,seedCount,totalNodes,oracle,by});

