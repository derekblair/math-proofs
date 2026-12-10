const A=[[5,119,505,163],[7,221],[7,169,1539],[3,71,109],[25,1991,147],[57]], pairs=[[0,1],[0,2],[1,2]];
const dy=x=>x>=4&&(x&(x-1))===0,spec=[],covered=new Set,connectors=[];
function sums(T,f){let W=[];const rec=(i,s)=>{if(i===T.length){f(s,W);return;}const k=T[i];for(const x of A[k]){W.push([k,x]);rec(i+1,s+x);W.pop();}};rec(0,0);}
for(let k=0;k<6;k++){
 // Each complete leg is a shared initial edge, a private core of x−2,
 // and a shared final edge; only the two private cores form an internal cycle.
 if(A[k].some(x=>x<3||x%2===0)||new Set(A[k]).size!==A[k].length)throw A[k];
 for(let i=0;i<A[k].length;i++)for(let j=i+1;j<A[k].length;j++)if(dy(A[k][i]+A[k][j]-4))throw A[k];
}
for(let k=0;k<3;k++){let S=new Set;sums([k,k+3],n=>{if(dy(n))S.add(n);});connectors.push([...S].sort((a,b)=>a-b));}
for(const [i,j] of pairs){
 sums([i,i+3,j,j+3],n=>{if(dy(n))throw {i,j,n,type:"internal cycle"};});
 const k=3-i-j,m=i===0?3:5,R={avoidDyadic:new Set,avoidShift:new Set,throughDyadic:new Set,DD:new Set,portPaths:new Set};
 for(const [idx,T] of [[i,j],[i+3,j+3],[i,k,k+3,j+3],[i+3,k,k+3,j]].entries()){
  sums(T,(d,W)=>{
   for(let a=m;a<=14;a++)if(dy(a+d+2))throw {i,j,a,d,type:"cross"};
   R.portPaths.add(d);
   if(dy(d))R[idx<2?"avoidDyadic":"throughDyadic"].add(d);
   if(idx<2&&dy(d+2))R.avoidShift.add(d);
   if(dy(d+m+1)){R.DD.add(d);W.forEach(([b,x])=>covered.add(b+"/"+x));}
  });
 }
 if(!R.avoidDyadic.size||!R.avoidShift.size||!R.throughDyadic.size)throw {i,j,R};
 spec.push(Object.fromEntries(Object.entries(R).map(([k,V])=>[k,[...V].sort((a,b)=>a-b)])));
}
if(covered.size!==A.flat().length)throw {covered,legs:A.flat().length};
if(connectors.some(x=>!x.length)||new Set(connectors.flat()).size!==connectors.flat().length)throw connectors;
let vertices=5+12+A.flat().reduce((n,x)=>n+x-3,0);
console.log({vertices,connectors,cover:covered.size,spec:spec.map(({portPaths,...R})=>({...R,paths:portPaths.length,minimum:portPaths[0]}))});
