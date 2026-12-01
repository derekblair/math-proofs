
"use strict";
function independentlyCheck(data){
 const isBit=(b,i)=>Math.floor(b/2**i)%2===1;
 const mask=z=>Math.floor(z/64);
 const local=[[0,3],[1,4],[2,5],[3,4],[3,5],[4,5]];
 function adjacency(n){return Array.from({length:n},()=>[]);}
 function add(A,x,y){
  if(x===y||A[x].includes(y))throw Error("duplicate or loop "+x+":"+y);
  A[x].push(y);A[y].push(x);
 }
 function allPath(A,s,t){
  let prev=-1,pos=s;const seq=[],seen=new Set;
  while(pos!==undefined && !seen.has(pos)){
   seen.add(pos);seq.push(pos);if(pos===t)break;
   const next=A[pos].find(x=>x!==prev);prev=pos;pos=next;
  }
  if(pos!==t||seq.length!==A.length)throw Error("not spanning path");
  if(!A.every((x,i)=>x.length===(i===s||i===t?1:2)))throw Error("degree");
  return seq;
 }
 function literal(word,k,d,e,f){
  if(word.length!==k)throw Error("wrong word length");
  const N=3*k,A=adjacency(2*N);
  const at=(j,r)=>r*k+j;
  word.forEach((x,i)=>{
   if(!Number.isInteger(x)||x<0||x>=512)throw Error("letter range");
   for(let r=0;r<3;r++)if(isBit(x,6+r)){
    const u=at(i,r);add(A,u,(u+1)%N);
   }
   for(let r=0;r<3;r++)if(isBit(x,r))add(A,at(i,r),N+at(i,r));
   for(let t=3;t<6;t++)if(isBit(x,t)){
    const [a,b]=local[t];const u=at(i,a),v=at(i,b);add(A,u,v);
    const w=(v-u+N)%N;if(w!==k&&w!==2*k)throw Error("wrong jump");
   }
  });
  return allPath(A,at(0,e),at(d,f));
 }
 function gadget(m,W){
  if(W.length!==4||mask(W[3])!==m)throw Error("bad gadget boundary");
  const A=adjacency(30);const loc=(i,r)=>i*6+r;
  for(let j=0;j<3;j++)if(isBit(m,j))add(A,24+j,loc(0,j));
  W.forEach((x,i)=>{
   for(let j=0;j<6;j++)if(isBit(x,j)){const [a,b]=local[j];add(A,loc(i,a),loc(i,b));}
   for(let j=0;j<3;j++)if(isBit(x,6+j))add(A,loc(i,j),i<3?loc(i+1,j):27+j);
  });
  if(!A.every((x,i)=>x.length===(i<24?2:+isBit(m,(i-24)%3))))throw Error("gadget degrees");
  const used=new Set,ways=[];
  for(let j=0;j<3;j++)if(isBit(m,j)){
   let a=24+j,pr=-1;const here=[];
   while(a<24||a===24+j){
    const b=A[a].find(x=>x!==pr);
    if(b===undefined||used.has(b))throw Error("gadget cycle or overlap");
    pr=a;a=b;used.add(b);if(b<24)here.push(b);
   }
   if(a!==27+j)throw Error("not an identity rail");
   ways.push([j,here]);
  }
  if([...used].filter(v=>v<24).length!==24)throw Error("gadget incomplete");
  return ways;
 }
 const gadgetPaths=data.gadgets.map((W,m)=>m>=1&&m<=6?gadget(m,W):null);
 const keys=new Set,orders=[];let checked=0;
 function materialize(W,h,i,a,b){
  const R=[];
  for(let j=0;j<=W.length;j++){
   if(j===h&&a)for(let v=0;v<a;v++)R.push(...data.gadgets[mask(W[h-1])]);
   if(j===i&&b)for(let v=0;v<b;v++)R.push(...data.gadgets[mask(W[i-1])]);
   if(j<W.length)R.push(W[j]);
  }
  return R;
 }
 for(const [k,d,e,f,W,h,i] of data.records){
  if(k<1||d<0||d>=k||!(e===0||e===3)||f<0||f>=6||d===0&&e===f||
    k%2===0&&d%2===0&&e<3&&f<3||
    (d===0?(k-1>4):(d-1>4||k-d-1>4)))throw Error("unexpected key");
  const a=d===0?k>1:d>1,b=d!==0&&k>d+1;
  if((a?(h<1||h>(d===0?k:d)||!gadgetPaths[mask(W[h-1])]):h!==0)||
     (b?(i<=d||i>k||!gadgetPaths[mask(W[i-1])]):i!==0))throw Error("bad pump site");
  const id=[k,d,e,f].join(",");
  if(keys.has(id))throw Error("duplicate key");keys.add(id);
  const path=literal(W,k,d,e,f);
  orders.push({k,d,e,f,h,i,W,path});
  for(let x=0;x<=(a?3:0);x++)for(let y=0;y<=(b?3:0);y++){
    const R=materialize(W,h,i,x,y);
    literal(R,k+4*(x+y),d===0?0:d+4*x,e,f);checked++;
  }
 }
 let expected=0;
 for(let e of [0,3])for(let f=0;f<6;f++)for(let k=1;k<=10;k++)for(let d=0;d<k;d++){
  if((d===0&&(e===f||k-1>4))||(d>0&&(d-1>4||k-d-1>4))||
    (k%2===0&&d%2===0&&e<3&&f<3))continue;
  if(!keys.has([k,d,e,f].join(",")))throw Error("missing case");expected++;
 }
 if(keys.size!==expected)throw Error("accounting");
 return {cases:expected,gadgets:6,checked,orders,gadgetPaths};
}

const fs=require("node:fs");
const r=independentlyCheck(JSON.parse(fs.readFileSync(process.argv[2],"utf8")));
console.log(JSON.stringify({cases:r.cases,gadgets:r.gadgets,checked:r.checked}));
