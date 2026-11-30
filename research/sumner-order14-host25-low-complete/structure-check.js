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


function modified(A,s){
 for(const [p,inc] of A.entries()){
  if(inc.length!==4||inc.some(([,t])=>t!==-s))continue;
  const W=inc.map(([i])=>i), set=new Set([p,...W]);
  for(const i of W){
   if(A[i].some(([,t])=>t!==s))continue;
   const seen=new Set(set), other=W.filter(j=>j!==i), roots=A[i].filter(([j])=>j!==p).map(([j])=>j);
   let good=true;
   for(const j of other){
    const u=A[j].filter(([w])=>w!==p);
    if(u.length!==2||u.some(([z,t])=>t!==s||A[z].length!==1||seen.has(z))){good=false;break;}
    for(const [z] of u)seen.add(z);
   }
   if(!good)continue;
   const fringe=[];
   for (const j of roots){
    if(seen.has(j)){good=false;break;}
    const todo=[[j,i]];
    for(let w=0;w<todo.length;w++){
     const [v,parent]=todo[w];
     if(seen.has(v)){good=false;break;}
     seen.add(v);fringe.push(v);
     for(const [z] of A[v])if(z!==parent)todo.push([z,v]);
    }
    if(!good)break;
   }
   if(good&&fringe.length===3&&seen.size===A.length)
    return {type:"modified-spoke",s,p,special:i,roots,forest:fringe.map(v=>[v,A[v].filter(([z])=>fringe.includes(z))])};
  }
 }
 return null;
}
function polarizedSpine(A,s){
 const internal=A.flatMap((E,i)=>E.length>=2?[i]:[]), M=new Set(internal);
 const P=internal.map(i=>A[i].filter(([j])=>M.has(j)));
 if(internal.length<8||P.some(E=>E.length>2))return null;
 const ends=internal.filter((_,i)=>P[i].length===1);if(ends.length!==2)return null;
 for(const x of ends){
  const y=ends.find(z=>z!==x),L=A[x].length-1,R=A[y].length-1;
  if(A[x].some(([,t])=>t!==s)||A[y].some(([,t])=>t!==-s)||L<1||R<1||A.length!==internal.length+L+R||A.length<2*internal.length-2)continue;
  const v=[x];while(v.length<internal.length){
   const next=A[v.at(-1)].find(([j])=>M.has(j)&&j!==v.at(-2));
   if(!next||v.includes(next[0]))break;v.push(next[0]);
  }
  if(v.length!==internal.length||v.at(-1)!==y)continue;
  return {type:"polarized-long-spine",L,R,v,signs:v.slice(1).map((z,i)=>A[v[i]].find(([j])=>j===z)[1]*s)};
 }
 return null;
}

function detect(A){
 const result=[];
 for(const s of [-1,1]){
  for(const R of [modified(A,s),polarizedSpine(A,s)])if(R)result.push(R);
  for(const [p,E] of A.entries()){
   if(E.length<2||E.some(([,t])=>t!==-s))continue;
   const used=new Set([p]), demand=[];
   for(const [i] of E){
    if(A[i].some(([,t])=>t!==s)||used.has(i))break;
    used.add(i);let d=0,good=true;
    for(const [j] of A[i])if(j!==p){
     if(A[j].length!==1||used.has(j)){good=false;break;}
     used.add(j);d++;
    }
    if(!good)break;
    demand.push(d);
   }
   if(demand.length===E.length&&used.size===A.length&&demand.some(d=>d))
    result.push({type:"sink-windmill",s,S:demand.reduce((a,b)=>a+b,0),r:E.length,demand:demand.sort((a,b)=>a-b)});
  }
  const U=A.flatMap((r,v)=>r.length>=2?[v]:[]); if(U.length<2)continue;
  const Uset=new Set(U), internal=v=>A[v].filter(([w])=>Uset.has(w));
  const source=U.filter(v=>internal(v).every(([,t])=>t===s));
  if(source.length!==1)continue;
  const start=source[0],seen=new Set();
  let v=start,good=true;
  while(true){
   if(seen.has(v)){good=false;break;}seen.add(v);
   const out=internal(v).filter(([,t])=>t===s);
   if(out.length===0)break;if(out.length!==1){good=false;break;}
   v=out[0][0];
  }
  if(!good||seen.size!==U.length)continue;
  if(U.some(z=>z!==start&&z!==v&&A[z].length!==2)||
    A[start].some(([,t])=>t!==s)||A[v].some(([,t])=>t!==-s))continue;
  const a=A[start].length-1,b=A[v].length-1,t=U.length-2;
  if(a<1||b<1||a+b+t+2!==A.length||3*t>A.length)continue;
  result.push({type:"opposed-broom",s,a,b,t});
 }
 return result;
}
function proofIntegers(){
 let count=0;
 for(let r=2;r<=20;r++)for(let S=1;S<=60;S++){
  let n=S+r+1,D0=S+r-1,N=2*n-3;
  if(D0<r||N!==2*D0+1||D0+1-r!==S||D0-(r-1)!==S)throw Error("one positive");
  for(let k=2;k<=Math.min(r,S);k++){
   const a=Math.floor((k-2)/2),D=D0-a;
   for(let h=2*a+2;h<N;h++){
    let m=N-h;
    if(Math.ceil((h+2*a+2)/2)<k){
     if(k%2!==1||h!==k-1||D-1!==(m-1)/2||m<=1)throw Error("boundary low regular");
    }
   }
   for(let j=1;j<=k;j++)for(let b=j;b<=S-(k-j);b++){
    const fail=j*(2*(b+r)-j-1), cost=Number(k%2===1);
    if(2*(j*D-cost)<=fail)throw Error("Hall margin");
    count++;
   }
  }
 }
 let brooms=0;
 for(let n=4;n<=70;n++)for(let t=0;t+4<=n&&3*t<=n;t++)for(let k=1;k<2*n-3;k++){
  const g=2*n-3-k;
  if(k<=n-t-1){if(n-k<t+1)throw Error("small cut");}
  else if(k<2*t||k*(g+2)<=2*t*g)throw Error("large cut");
  brooms++;
 }
 return {windmillSubsets:count,broomCutCases:brooms};
}
function compute(keys){
 const witnesses=[],left=[];
 for(const key of keys){
  const A=[];decodeTree(key,A,null,0); if(A.length!==14)throw Error("key order");
  const W=detect(A);
  if(W.length)witnesses.push({key,W});
  else left.push(key);
 }
 return {witnesses,left,arithmetic:proofIntegers()};
}
const fs=require("node:fs");
const keys=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
if(new Set(keys).size!==keys.length)throw Error("duplicate keys");
console.log(JSON.stringify(compute(keys)));