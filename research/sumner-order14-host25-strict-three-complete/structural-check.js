"use strict";
function decodeTree(x,A,p,sgn){
 const s=x.toString(2);let q=1;
 function assemble(p,sign){
  const v=A.length;A.push([]);
  if(p!==null){A[p].push([v,sign]);A[v].push([p,-sign]);}
  while(s[q]==="1"){q++;const bit=s[q++];assemble(v,bit==="1"?1:-1);}
  if(s[q++]!=="0")throw Error('decode');
 }
 assemble(p,sgn);
 if(q!==s.length)throw Error('packed trailing bits');
}

const id=1882725389528,A=[];decodeTree(id,A,null,0);
const shape=[];
for(const s of [-1,1])for(const [p,E] of A.entries()){
 if(E.length!==4||E.some(([,d])=>d!==-s))continue;
 const centers=E.map(([q])=>q), U=new Set([p,...centers]), info=[];
 let ok=true;
 for(const q of centers){
  const edge=A[q].filter(([v])=>v!==p);
  if(edge.some(([v])=>A[v].length!==1||U.has(v))){ok=false;break;}
  for(const [v] of edge)U.add(v);
  info.push({q,out:edge.filter(([,d])=>d===s).length,into:edge.filter(([,d])=>d===-s).length});
 }
 if(ok&&U.size===14&&info.filter(x=>x.out===2&&x.into===0).length===3&&info.filter(x=>x.out===2&&x.into===1).length===1)
  shape.push({s,p,centers:info});
}
const opposite=A.flatMap(e=>[-1,1].flatMap(s=>e.some(([w,d])=>d===s&&A[w].length===1)?[e.filter(([,d])=>d===-s).length]:[]));
if(A.length!==14||shape.length!==1||Math.max(...opposite)!==3)throw Error("literal scope");
for(let m=1;m<=21;m++){const h=25-m;if(m*(h+4)<8*m)throw Error("predecessor averaging");}
if(11-4-3!==4||3*5+3*3+3+3+3!==33||3*5+3*3+3+3+2!==32||22+2*11<=33||21-4<6)throw Error("seat arithmetic");
console.log(JSON.stringify({id,maximumOppositeDegree:3,shape}));