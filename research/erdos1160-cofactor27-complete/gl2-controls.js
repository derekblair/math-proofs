"use strict";
const mod=(a,q)=>(a%q+q)%q, key=(a,q)=>a.reduce((z,x)=>z*q+x,0);
const I=[1,0,0,1];
const mul=(a,b,q)=>[0,1,2,3].map(i=>(a[2*(i>>1)]*b[i&1]+a[2*(i>>1)+1]*b[2+(i&1)])%q);
const det=(a,q)=>mod(a[0]*a[3]-a[1]*a[2],q);
function generated(G,q){
  const list=[I], seen=new Set([key(I,q)]);
  for(let n=0;n<list.length;n++)for(const g of G){const k=mul(list[n],g,q),j=key(k,q);if(!seen.has(j)){seen.add(j);list.push(k);}}
  return list;
}
const q=3, all=[];
for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++)for(let d=0;d<q;d++){const x=[a,b,c,d];if(det(x,q))all.push(x);}
const S=[{l:[I],g:[]}], sKey=g=>g.map(x=>key(x,q)).sort((x,y)=>x-y).join(","), known=new Set([sKey([I])]);
for(let i=0;i<S.length;i++)for(const a of all){if(S[i].l.some(b=>key(b,q)===key(a,q)))continue;const g=[...S[i].g,a], l=generated(g,q),k=sKey(l);
 if(!known.has(k)){known.add(k);S.push({l,g});}}
const divis3=S.filter(({l})=>l.length%3===0);
const exceptional=divis3.filter(({l})=>l.filter(x=>key(x,q)!==key(I,q)&&key(mul(mul(x,x,q),x,q),q)===key(I,q)).length>2);
const ex=exceptional.map(({l})=>[l.length,l.every(x=>det(x,q)===1)]).sort((a,b)=>a[0]-b[0]);
if(JSON.stringify(ex)!=="[[24,true],[48,false]]")throw Error("Unexpected GL2(3) subgroup");
const trans=[];
for(const q of [3,5,7,11,13]){const got=generated([[1,1,0,1],[1,0,1,1]],q);if(got.length!==q*(q*q-1)||!got.every(x=>det(x,q)===1))throw Error("Generation");trans.push([q,got.length]);}
console.log(JSON.stringify({GL2_3:all.length,subgroups:S.length,divis3:divis3.length,exceptional:ex,transvection_controls:trans}));

