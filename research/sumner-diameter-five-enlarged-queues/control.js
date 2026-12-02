// Run with Node.js.
const result = (function () {

let seed=563221;
function random(){ seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296; }
const assert=(condition,label)=>{if(!condition)throw Error(label)};
const range=n=>Array.from({length:n},(_,i)=>i);
const sum=arr=>arr.reduce((s,v)=>s+v,0);
function core(edges,vertices,left,right,into){
 const k=left+right, r=k+(left===0 || right===0 ? 1 : 0), pivotSet=vertices.slice(0,2*r);
 const arc=(v,w)=>into?edges[v][w]:edges[w][v];
 const deg=new Map(pivotSet.map(v=>[v,pivotSet.filter(w=>arc(w,v)).length]));
 const high=pivotSet.filter(v=>deg.get(v)>=r);
 let c,d;
 if(high.length===1){
   d=high[0]; c=pivotSet.find(v=>v!==d);
   assert(deg.get(d)===2*r-1&&deg.get(c)===r-1,"unique extremum");
 }else{
   assert(high.length>=2,"no extremum");
   [c,d]=high;
   if(!arc(c,d)) [c,d]=[d,c];
 }
 const used=new Set([c,d]), roots=[[],[]];
 const pools=[c,d].map(v=>pivotSet.filter(w=>!used.has(w)&&arc(w,v)));
 assert(pools[0].length>=left&&pools[1].length>=right&&new Set(pools.flat()).size>=k,"core Hall");
 const need=[left,right];
 for(let i=0;i<2;i++){
   for(const w of pools[i].filter(v=>!pools[1-i].includes(v)).slice(0,need[i])) {
     roots[i].push(w);used.add(w);
   }
 }
 for(let i=0;i<2;i++){
   for(const w of pools[i].filter(v=>!used.has(v)).slice(0,need[i]-roots[i].length)) {
     roots[i].push(w);used.add(w);
   }
 }
 assert(roots[0].length===left&&roots[1].length===right&&used.size===k+2&&arc(c,d),"core output");
 return {centers:into?[c,d]:[d,c],roots:into?roots:roots.reverse()};
}
const stats={smallCores:0,smallPartitions:0,hosts:0,lowGood:0,oneGood:0,enteringCore:0,leavingCore:0,oldPivotTestBothFail:0,sharpThresholdFamilies:0,nonzeroWrongWay:0,smallClass:0,emptyRoleHosts:0,bothSignsUnsplitHosts:0};
for(const k of [2,3]) {
 const V=range(2*k), pairs=V.flatMap(i=>V.filter(j=>j>i).map(j=>[i,j]));
 const edges=V.map(()=>V.map(()=>false));
 for(let mask=0;mask<2**pairs.length;mask++){
   for(let a=0;a<pairs.length;a++){
     const [i,j]=pairs[a];edges[i][j]=Boolean(mask&(1<<a));edges[j][i]=!edges[i][j];
   }
   stats.smallCores++;
   for(let left=0;left<=k-1;left+=k-1) for(const into of [false,true]){
     core(edges,V,left,k-1-left,into);stats.smallPartitions++;
   }
   for(let left=1;left<k;left++) for(const into of [false,true]){
     core(edges,V,left,k-left,into);stats.smallPartitions++;
   }
 }
}
function values(lists){
 let A=lists[0].length+lists[2].length,B=lists[1].length+lists[3].length;
 const F=sum(lists.map(sum)), U=F+A+Math.floor((B+1)/2), V=F+B+Math.floor((A+1)/2);
 const Q=lists.map(v=>Math.max(0,...v.map((b,i)=>2*b+sum(v.slice(0,i))+i)));
 const M=lists.map(v=>sum(v)+v.length), cap=[U,V,U,V];
 return {A,B,F,U,V,Q,M,cap};
}
const family=k=>[[1,1],[1],Array(k).fill(1),[3*k+3+Math.floor((k+3)/2),...Array(k-1).fill(1)]];
for(let k=2;k<=1000;k++){
 const lists=family(k), {A,B,F,U,V,Q,M,cap}=values(lists);
 assert(Q[3]===V&&Q[3]>F+B-1&&2*lists[3][0]<F+A+B-1,"boundary family");
 for(let i=0;i<4;i++)assert(Q[i]<=cap[i],"individual queue");
 for(const i of [0,1])for(const j of [2,3])assert(Q[i]+M[j]<=cap[i]||Q[j]+M[i]<=cap[j],"cross queue");
 stats.sharpThresholdFamilies++;
}
for(let trial=0;trial<2400;trial++){
 const k=2+trial%8;
 let lists=trial%3===0?family(k):[0,1,2,3].map(()=>Array(1+Math.floor(random()*6)).fill(1));
 if(trial%5===1){ lists[0]=[]; }
 if(trial%5===2){ lists[0]=[]; lists[3]=[]; lists[1][0]+=2; }
 const requireH=lists[0].length&&lists[2].length?0:2;
 const requireL=lists[1].length&&lists[3].length?0:2;
 const {A,B,F,U,V}=values(lists), n=A+B+F+2, size=2*n-2, vertices=range(size);
 const edges=vertices.map(()=>vertices.map(()=>false));
 const split=trial%7===0?A+2:trial%7===1?size-B-2:Math.floor(size*(.21+.58*random()));
 const cut=new Set(vertices.slice(0,split));
 const regular=trial%3!==1;
 const rate=[1,.995,.98,.95,.88,.76,.63][trial%7];
 for(let i=0;i<size;i++)for(let j=i+1;j<size;j++){
   let ij;
   if(cut.has(i)!==cut.has(j))ij=random()<rate;
   else {
     const base=cut.has(i)?split:size-split;
     ij=regular?j-i<=Math.floor(base/2):random()<.5;
   }
   edges[i][j]=ij;edges[j][i]=!ij;
 }
 const od=edges.map(row=>row.filter(Boolean).length);
 const H=vertices.filter(v=>size-1-od[v]<=U),L=vertices.filter(v=>od[v]<=V);
 const g=size-H.length-L.length;
 stats.hosts++;
 if(g>1)continue;
 stats.lowGood++;
 if(requireH||requireL)stats.emptyRoleHosts++;
 if(requireH&&requireL)stats.bothSignsUnsplitHosts++;
 if(g===1)stats.oneGood++;
 const cH=H.filter(v=>L.filter(w=>edges[v][w]).length>=B);
 const cL=L.filter(v=>H.filter(w=>edges[w][v]).length>=A);
 assert(H.length>=A&&L.length>=B&&2*cH.length>=H.length&&2*cL.length>=L.length,"degree filter");
 if(H.length<V+A&&L.length<U+B)stats.oldPivotTestBothFail++;
 if(H.length<2*A+2||L.length<2*B+2)stats.smallClass++;
 if(L.some(v=>H.some(w=>edges[v][w])))stats.nonzeroWrongWay++;
 let centers, rH, rL;
 if(cH.length>=2*A+requireH){
   const a=core(edges,cH,lists[0].length,lists[2].length,true);
   centers=a.centers;rH=a.roots;rL=[[],[]];stats.enteringCore++;
 }else{
   assert(cL.length>=2*B+requireL,"both classes undersized");
   const a=core(edges,cL,lists[3].length,lists[1].length,false);
   centers=a.centers;rL=a.roots;rH=[[],[]];stats.leavingCore++;
 }
 const occupied=new Set([...centers,...rH.flat(),...rL.flat()]);
 function pick(set,accept){
   const w=set.find(v=>!occupied.has(v)&&accept(v));assert(w!==undefined,"greedy seat");
   occupied.add(w);return w;
 }
 for(let i=0;i<2;i++){
   const v=centers[i];
   while(rH[i].length<lists[2*i].length)rH[i].push(pick(H,w=>edges[w][v]));
   while(rL[i].length<lists[2*i+1].length)rL[i].push(pick(L,w=>edges[v][w]));
   assert(rH[i].every(w=>edges[w][v])&&rL[i].every(w=>edges[v][w]),"ownership");
 }
 assert(edges[centers[0]][centers[1]],"central arc");
 for(let i=0;i<2;i++){
   for(let j=0;j<rH[i].length;j++)for(let t=0;t<lists[2*i][j];t++)pick(vertices,w=>edges[rH[i][j]][w]);
   for(let j=0;j<rL[i].length;j++)for(let t=0;t<lists[2*i+1][j];t++)pick(vertices,w=>edges[w][rL[i][j]]);
 }
 assert(occupied.size===n,"full embedding");
}
return stats;
})();
console.log(JSON.stringify(result));
