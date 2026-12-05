
function choose(A,k,start=0,V=[],out=[]){
 if(!k){out.push(V.slice());return out;}
 for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}return out;
}
function canon53(a,b){
 const sorted=x=>x.slice().sort((u,v)=>u-v);
 const key=(A,B)=>sorted(A).join(",")+"/"+sorted(B).join(",");
 const int=b.filter(i=>i<6), ext=b.length-int.length; let best=null;
 for(let k=0;k<3;k++)for(let mask=0;mask<8;mask++){
  const A=a.map(i=>2*((Math.floor(i/2)+k)%3)+((i%2)^((mask>>Math.floor(i/2))&1)));
  const B=int.map(i=>2*((Math.floor(i/2)+k)%3)+((i%2)^((mask>>((Math.floor(i/2)+1)%3))&1)));
  for(let j=0;j<ext;j++)B.push(6+j);
  const s=key(A,B); if(best===null||s<best)best=s;
 }
 return best;
}
function check53(){
 const E=[];
 for(let i=0;i<6;i++){E.push([i,(i+1)%6],[i,6+i]);for(let j=0;j<2;j++){
  const b=12+2*i+j;E.push([6+i,b],[b,24+2*i+j]);if(i%2)E.push([b,12+2*((i+1)%6)+j]);
 }}
 const ekey=([a,b])=>Math.min(a,b)+":"+Math.max(a,b), S=new Set(E.map(ekey)); let tested=0;
 for(let k=0;k<3;k++)for(let mask=0;mask<8;mask++){
  const f=x=>{if(x<12){const b=x-x%6;return b+(x%6+2*k)%6;}
   const b=x<24?12:24,i=Math.floor((x-b)/2),j=x%2,p=(i%2?(i+1)%6:i)/2;
   return b+2*((i+2*k)%6)+(j^((mask>>p)&1));
  };
  if(new Set(Array.from({length:36},(_,i)=>f(i))).size!==36)throw Error("not permutation");
  for(const [a,b] of E){if(!S.has(ekey([f(a),f(b)])))throw Error("not automorphism");tested++;}
 }
 const out=[];
 for(let t=0;t<=3;t++){
  let raw=0,count=0, C=new Set(),U=new Set();
  for(let a of choose([0,1,2,3,4,5],t))for(let b of choose(Array.from({length:16},(_,i)=>i),3-t)){
   raw++;const c=canon53(a,b),k=a.join(",")+"/"+b.join(",");U.add(c);
   if(c===k){count++;C.add(k);}
  }
  if([...U].some(c=>!C.has(c))||C.size!==count||U.size!==C.size)throw Error("orbital coverage");
  out.push({t,raw,count});
 }
 return {tested,out};
}

console.log(JSON.stringify(check53()));
