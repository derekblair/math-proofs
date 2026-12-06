'use strict';
function assert(c,msg){if(!c)throw Error(msg);}
const fixed=Array.from({length:5},(_,i)=>[2*i,2*i+1]);
const red=[[1,2],[3,4],[5,6],[7,8]];
const strip=[[0,1],[0,2],[1,2],[1,3],[2,3],[2,4],[3,4]];
const attach=[0,0,1,3,4,4];
const items=[
 {name:'mixed-only obstruction',blue:[[2,5],[3,8],[0,9]],ports:[6,1,0,9,7,4],
  R:[[6,7],[4,5,2,3,8,9,0,1]],expected:[[15,1],[37,0],[48,1],[112,0]]},
 {name:'full macro-trace obstruction',blue:[[0,3],[2,7],[6,9]],ports:[1,4,0,9,8,5],
  R:[[1,0,3,2,7,6,9,8],[4,5]],expected:[[15,1],[52,0],[98,0],[112,0]]}
];
const mask=(E,m)=>E.filter((_,i)=>(m>>i)&1);
function graph(n,E){let A=Array.from({length:n},()=>[]);for(let [u,v] of E){A[u].push(v);A[v].push(u);}return A;}
function components(A){let seen=new Set(),out=[];for(let u=0;u<A.length;u++){if(seen.has(u))continue;let q=[u];seen.add(u);for(let i=0;i<q.length;i++)for(let v of A[q[i]])if(!seen.has(v)){seen.add(v);q.push(v);}out.push(q);}return out;}
function pathValid(A,p){return new Set(p).size===p.length&&p.every((v,i)=>i===0||A[v].includes(p[i-1]));}
function macro(item){
 const E=red.concat(item.blue),out=[],degreeCases=[];
 assert(pathValid(graph(10,fixed.concat(red)),Array.from({length:10},(_,i)=>i)),'Q');
 assert(item.R.every(p=>pathValid(graph(10,fixed.concat(item.blue)),p))&&new Set(item.R.flat()).size===10,'R');
 for(let m=0;m<128;m++){
  let A=graph(10,fixed.concat(mask(E,m)));
  if(A.some((a,v)=>a.length<1||a.length>2||a.length===1&&!item.ports.includes(v)))continue;
  degreeCases.push(m);
  let C=components(A),end=C.map(q=>q.filter(v=>A[v].length===1));
  if(end.some(q=>q.length!==2))continue;
  let wires=end.map(p=>p.map(v=>attach[item.ports.indexOf(v)]));
  const mixed=end.length===1&&end[0].some(v=>v===0||v===9)&&end[0].some(v=>v!==0&&v!==9);
  const split=end.length===2&&end.every(q=>q.some(v=>v===0||v===9))&&end.some(q=>q.includes(0))&&end.some(q=>q.includes(9));
  assert(!mixed&&!split,'mixed trace unexpectedly found');
  let count=0;
  for(let k=0;k<128;k++){
   let D=graph(5,wires.concat(mask(strip,k)));
   if(D.every(a=>a.length===2)&&components(D).length===1)count++;
  }
  out.push([m,count]);
 }
 assert(JSON.stringify(out)===JSON.stringify(item.expected),'trace census mismatch');
 return {degreeCases,out};
}
function host(item){
 const E=red.concat(item.blue),ext=E.slice();
 for(let i=0;i<5;i++){
  let a=10+5*i;
  for(let j=0;j<5;j++)for(let k=j+1;k<5;k++)if(!(j===0&&k===1)&&!(j===2&&k===3))ext.push([a+j,a+k]);
  ext.push([2*i,a],[2*i,a+1],[2*i+1,a+2],[2*i+1,a+3]);
 }
 return ext.concat(strip.map(p=>p.map(v=>v+35)),item.ports.map((v,i)=>[v,attach[i]+35]));
}
function edgeConnectivityAtLeast4(n,E){
 // Enumerate all triples; a smaller deleted set is contained in a triple.
 let A=Array.from({length:n},()=>[]);for(let i=0;i<E.length;i++){let [u,v]=E[i];A[u].push([v,i]);A[v].push([u,i]);}
 let tested=0;for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++)for(let k=j+1;k<E.length;k++){
  let seen=new Uint8Array(n),Q=[0];seen[0]=1;
  for(let a=0;a<Q.length;a++)for(let [v,e]of A[Q[a]])if(!seen[v]&&e!==i&&e!==j&&e!==k){seen[v]=1;Q.push(v);}
  assert(Q.length===n,'3-edge disconnection');tested++;
 }return tested;
}
function literalSmall(item){
 const to15=v=>3*Math.floor(v/2)+2*(v%2);
 const E=red.concat(item.blue).map(p=>p.map(to15));
 for(let i=0;i<5;i++)E.push([3*i,3*i+1],[3*i+1,3*i+2]);
 E.push(...strip.map(p=>p.map(v=>v+15)),...item.ports.map((v,i)=>[to15(v),attach[i]+15]));
 let A=graph(20,E),H=0,calls=0;
 function dfs(p,S){calls++;let u=p.at(-1);if(p.length===20){if(A[u].includes(0)&&p[1]<u)H++;return;}for(let v of A[u])if(!(S>>v&1))dfs(p.concat(v),S|1<<v);}
 dfs([0],1);return {H,calls};
}
function localCount(){let a=[0,1,2,3,4],n=0,A=graph(5,[[0,2],[0,3],[0,4],[1,2],[1,3],[1,4],[2,4],[3,4]]);function rec(i){if(i===5){if(a[0]<2&&a[4]>=2&&a[4]<=3&&pathValid(A,a))n++;return;}for(let j=i;j<5;j++){[a[i],a[j]]=[a[j],a[i]];rec(i+1);[a[i],a[j]]=[a[j],a[i]];}}rec(0);return n;}
let results=[];for(let item of items){
 let E=host(item),A=graph(40,E),keys=E.map(p=>p.slice().sort((a,b)=>a-b).join(','));
 assert(E.length===80&&new Set(keys).size===80&&A.every(a=>a.length===4),'quartic');
 results.push({name:item.name,macro:macro(item),literalSmall:literalSmall(item),
     tripleDeletions:edgeConnectivityAtLeast4(40,E)});
}
assert(results[1].literalSmall.H===1,'literal full trace');
assert(localCount()===12,'local traverse count');
console.log(JSON.stringify({results,localCount:localCount(),fullHostCycles:12**5},null,2));
