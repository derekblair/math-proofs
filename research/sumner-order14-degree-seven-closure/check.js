"use strict";
// node check.js — only built-in ECMAScript; no packages or inputs.
const fail=(s)=>{throw Error(s)};
const range=n=>[...Array(n).keys()];
const pc=x=>x.toString(2).replace(/0/g,'').length;
function rosters(){
 const types=new Map();
 for(const i of range(5))for(const j of range(5))for(const k of range(5)){
  const p=[i,j,k],d=Array(5).fill(1),E=[];
  for(const v of p)d[v]++;
  for(const v of p){const u=d.indexOf(1);E.push([u,v]);d[u]--;d[v]--;}
  E.push(range(5).filter(u=>d[u]===1));
  for(const m of range(16)){
   const A=range(5).map(()=>[]);
   E.forEach(([u,v],i)=>{let s=(m>>i&1)?1:-1; A[u].push([v,s]);A[v].push([u,-s]);});
   for(const r of range(5)){
    const enc=(u,p)=>"("+A[u].filter(([v,e])=>v!==p)
        .map(([v,e])=>(e===1?"+":"-")+enc(v,u)).sort().join("")+")";
    const path=A.every(row=>row.length<=2);
    const nonanti=path&&A.some(row=>row.length===2&&row[0][1]!==row[1][1]);
    types.set(enc(r,-1),{A,r,nonanti});
   }
  }
 }
 if(types.size!==107)fail("five-roster key count");
 const W=[...types].filter(([,w])=>!w.nonanti).sort(([a],[b])=>a<b?-1:a>b?1:0);
 if(W.length!==71)fail("resolved non-antidirected path scope");
 return W;
}
function roots(D,{A,r},graft){
 const omit=A.map((row,u)=>graft&&u!==r&&row.length===1&&row[0][1]===1);
 // Remaining vertices need not be in tree order. Check all previous
 // neighbors each time, regardless of labeling; root is assigned first.
 const order=[r,...range(5).filter(u=>u!==r&&!omit[u])];
 let mask=0;
 for(const v of range(D.length)){
  const img=new Int8Array(5).fill(-1);img[r]=v;
  function visit(i,used){
   if(i===order.length)return true;
   const z=order[i];
   loop:for(let x=0;x<D.length;x++){
    if(used>>x&1)continue;
    for(const [y,e] of A[z])if(img[y]>=0){
     if(!(e===1?D[x]>>img[y]&1:D[img[y]]>>x&1))continue loop;
    }
    img[z]=x;
    if(visit(i+1,used|1<<x))return true;
    img[z]=-1;
   }
   return false;
  }
  if(visit(1,1<<v))mask|=1<<v;
 }
 return mask;
}
function census(n,W){
 const fixed=[[0,1],[0,2],[0,3],[1,2],[2,3],[3,1]];
 for(let v=4;v<n;v++)fixed.push([v,0]);
 const free=[];
 for(let v=0;v<n;v++)for(let w=v+1;w<n;w++)
  if(!fixed.some(([a,b])=>(a===v&&b===w)||(a===w&&b===v)))free.push([v,w]);
 const N=new Uint16Array(n),out=new Uint8Array(n),inc=new Uint8Array(n);
 const goodS=range(1<<n).filter(x=>pc(x)===5);
 let hosts=0,checks=0;
 const missesOnlyB=new Map(),missesGraft=new Map();
 const add=(map,k)=>map.set(k,1+(map.get(k)??0));
 for(const [a,b] of fixed){N[a]|=1<<b;out[a]++;inc[b]++;}
 function walk(i){
  if(i===free.length){
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(!(N[a]&N[b]))return;
   hosts++;
   for(const [key,w] of W){
    const R=roots(N,w,true), R0=roots(N,w,false);
    for(const S of goodS){
     checks++;
     if(!(R&S))add(missesGraft,key);
     if(!(R0&S))add(missesOnlyB,key);
    }
    // Independently compare explicit S checks with complement test.
    if(goodS.some(S=>!(R&S))!==(n-pc(R)>=5))fail("subset criterion");
   }
   return;
  }
  const [a,b]=free[i];
  for(const [v,w] of [[a,b],[b,a]]){
   if(out[v]===5||inc[w]===n-4)continue;
   N[v]|=1<<w;out[v]++;inc[w]++;
   walk(i+1);
   N[v]^=1<<w;out[v]--;inc[w]--;
  }
 }
 walk(0);
 return {n,freeArcs:free.length,hosts,checks,allInB:W.length-missesOnlyB.size,
  plusGraft:W.length-missesGraft.size,unsettled:[...missesGraft]};
}
const W=rosters(), a=census(7,W), b=census(8,W);
const center="(+()+()+()+())", leaf="(-(+()+()+()))";
if(a.freeArcs!==12||b.freeArcs!==18||a.hosts!==6||b.hosts!==744||
   a.allInB!==67||b.allInB!==70||
   a.unsettled.map(([k])=>k).sort().join("|")!==[center,leaf].sort().join("|")||
   b.unsettled.map(([k])=>k).join("|")!==center)fail("small host census mismatch");
const seats=range(5).map(i=>{
 const b=7+i,m=26-b,E=5*b-b*(b-1)/2;
 if(m-14<1)fail("outside parent availability");
 return [b,m,E,b-Math.floor(E/(m-14)),m-Math.min(2,E)];
});
if(seats.map(row=>row[3]).join(",")!=="5,5,6,8,11"||Math.min(...seats.map(row=>row[4]))!==14)fail("outside root seats");
if(19-15!==4||7-Math.floor(14/4)!==4||
   19-Math.floor(14/3)<2||4+5<=7||5-2<3||
   14-9<4||Math.ceil((36-27)/2)!==5||6+5<=9||4<=9-6)
 fail("special resource inequalities");
console.log(JSON.stringify({rootedOrder5:107,residual:W.length,checks:[a,b],seats,
 previousScope:1634,addedScope:W.length,conditionalScope:1634+W.length},null,2));
