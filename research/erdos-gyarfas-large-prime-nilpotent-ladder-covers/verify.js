"use strict";
const assert=require("node:assert/strict");
const C={
 theta:{scale:64,edges:[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],
   U:1,V:4,A:[1,4],X:[1,0,3,4],Y:[1,2,5,4]},
 b1:{scale:16,edges:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],
   U:0,V:4,A:[0,4],X:[0,3,2,1,0],Y:[4,7,6,5,4]},
 b2:{scale:16,edges:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]],
   U:0,V:4,A:[0,8,4],X:[0,3,2,1,0],Y:[4,7,6,5,4]}
};
const thetaTop=[["E",4],["S",1],["E",3],["N",3],["E",4],["S",2]];
const thetaBottom=[["N",1],["E",2],["S",2],["E",10],["N",1],["W",1]];
const extend=(W,a)=>{assert.equal(W.at(-1),a[0]);W.push(...a.slice(1));};
const rev=A=>A.slice().reverse();
function baseRoute(T,routes){
 const W=[T.U];
 for(const [dir,n] of routes)for(let i=0;i<n;i++){
   if(dir==="A"){extend(W,T.A);continue;}
   if(dir==="a"){extend(W,rev(T.A));continue;}
   const P=dir==="E"?T.X:dir==="W"?rev(T.X):dir==="N"?T.Y:rev(T.Y);
   if(W.at(-1)!==P[0])extend(W,W.at(-1)===T.U?T.A:rev(T.A));
   extend(W,P);
 }
 if(W.at(-1)!==T.U)extend(W,rev(T.A));
 return W;
}
function certificate(name,T){
 let span;
 const routes=[];
 if(name==="theta") {
  // The top and bottom grid rows have spacing 11. Each rung moves S15,E1.
  span=11;
  for(let i=0;i<4;i++){
   routes.push([i,i+1,[i*span,0],thetaTop]);
   routes.push([5+i,6+i,[i*span+1,-15],thetaBottom]);
  }
  for(let i=0;i<5;i++)routes.push([i,i+5,[i*span,0],[["S",15],["E",1]]]);
 }else{
  span=4;const t=name==="b1"?1:0,h=name==="b1"?2:3;
  for(let i=0;i<4;i++){
   routes.push([i,i+1,[i*span,0],[["E",4]]]);
   routes.push([5+i,6+i,[i*span+t,h],[["E",4]]]);
  }
  for(let i=0;i<5;i++)routes.push([i,i+5,[i*span,0],
    name==="b1"?[["N",1],["E",1],["N",1]]:[["N",3]]]);
 }
 const endpoints=new Map(), distinct=new Set(),states=[],vertexKey=x=>x.join(",");
 const phase=([v,a,b])=>v+","+a+","+b;
 function put(s){
   const k=phase(s);assert(!distinct.has(k));distinct.add(k);states.push(s);
 }
 for(const [u,v,[x,y],R] of routes){
   // Theta's chosen positive vertical arm has voltage -y; the barbells have +y.
   const W=baseRoute(T,R);assert.equal(W.length-1,T.scale);
   let X=x,Y=name==="theta"?-y:y;
   const coords=[[W[0],X,Y]];
   for(let i=1;i<W.length;i++){
     const f=T.edges.find(([a,b])=>a===W[i-1]&&b===W[i]||b===W[i-1]&&a===W[i]);assert(f);
     const g=f[2]*(f[0]===W[i-1]?1:-1);
     if(Math.abs(g)===1)X+=Math.sign(g);if(Math.abs(g)===2)Y+=Math.sign(g);
     coords.push([W[i],X,Y]);
   }
   coords.forEach((s,i)=>{
     const a=i===0?u:i===W.length-1?v:null;
     if(a===null)put(s);
     else if(endpoints.has(a))assert.deepEqual(endpoints.get(a),s);
     else {endpoints.set(a,s);put(s);}
   });
 }
 assert.equal(endpoints.size,10);assert.equal(routes.length,13);assert.equal(distinct.size,13*T.scale-3);
 const spanDiff=[0,0];let checks=0;
 for(let i=0;i<states.length;i++)for(let j=0;j<i;j++)if(states[i][0]===states[j][0]){
  checks++;
  for(let t=1;t<=2;t++)spanDiff[t-1]=Math.max(spanDiff[t-1],Math.abs(states[i][t]-states[j][t]));
 }
 console.log(JSON.stringify({name,scale:T.scale,vertices:states.length,checks,spanDiff}));
}
for(const [name,T] of Object.entries(C))certificate(name,T);
