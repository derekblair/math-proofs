'use strict';
// Literal 3-connected four-component derangement and same-blue red cap rescue.
const ok=(x,s)=>{if(!x)throw Error(s);},key=(a,b)=>a<b?a+':'+b:b+':'+a,eq=(x,y)=>key(...x)===key(...y);
const cyc=L=>L.map((v,i)=>[v,L[(i+1)%L.length]]);
let seed=197143;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
const X=[3,4,5,6,7],Y=[8,9,10,11,12,13,14,15], H=[0,...X,1,...Y,2];
const red=cyc(H), redSet=new Set(red.map(p=>key(...p)));
const trial=(poly)=>{
 const B=[[3,5,7],poly.slice(0,3),poly.slice(3,6),[2,4,6,0,...poly.slice(6),1]];
 const blue=B.flatMap(cyc);if(blue.some(p=>redSet.has(key(...p))))return;
 const E=[...red,...blue], A=Array.from({length:16},()=>[]);
 E.forEach(([a,b])=>{A[a].push(b);A[b].push(a);});if(A.some(a=>a.length!==4||new Set(a).size!==4))return;
 for(let u=0;u<16;++u)for(let v=u+1;v<16;++v){
  const a=H.find(z=>z!==u&&z!==v),W=[a],seen=new Set([a]);
  while(W.length)for(const z of A[W.pop()])if(z!==u&&z!==v&&!seen.has(z)){seen.add(z);W.push(z);}
  if(seen.size!==14)return;
 }
 // Reduced graph on S union X. Synthetic f closes red Y path, b closes blue Y path.
 const keep=A.map((_,i)=>i<8), edges=E.filter(([a,b])=>keep[a]&&keep[b]);const f=edges.length,g=f+1;
 edges.push([1,2],[0,1]);const Ab=Array.from({length:8},()=>[]);
 edges.forEach(([a,b],id)=>{Ab[a].push([b,id]);Ab[b].push([a,id]);});
 if(!Ab.every(a=>a.length===4))return;
 const e0=edges.findIndex(e=>eq(e,[1,7])),base=red.filter(([a,b])=>keep[a]&&keep[b]).concat([[1,2]]), baseKey=base.map(p=>key(...p)).sort().join('|');
 let alt=null, seenAlt=0;
 function go(a,I,V,ids){
  if(V.length===8){
   for(const [w,j] of Ab[a])if(w===0&&j!==g&&j>ids[0]){
    const used=[...ids,j];if(!used.includes(f)||!used.includes(e0))continue;
    if(used.map(i=>key(...edges[i])).sort().join('|')===baseKey)continue;
    ++seenAlt;alt??=V.slice();
   }
   return;
  }
  for(const [w,j] of Ab[a])if(j!==g&&!(I>>w&1))go(w,I|(1<<w),V.concat(w),ids.concat(j));
 }
 go(0,1,[0],[]);if(!alt)return;
 const expanded=[];
 for(let i=0;i<alt.length;++i){const a=alt[i],b=alt[(i+1)%alt.length];expanded.push(a);if(a===1&&b===2)expanded.push(...Y);if(a===2&&b===1)expanded.push(...Y.slice().reverse());}
 ok(new Set(expanded).size===16&&cyc(expanded).every(p=>E.some(q=>eq(p,q))),'graft exact');
 return {blue:B,alt,expanded,verifiedPairs:120,seenAlt};
};
let answer;
for(let i=0;i<10000&&!answer;i++){
 const p=Y.slice();for(let j=p.length-1;j>0;--j){const k=rng(j+1);[p[j],p[k]]=[p[k],p[j]];}answer=trial(p);
}
ok(answer,'construct deranged fixture');console.log(JSON.stringify(answer));
