"use strict";
const D=65536n;
function lb(h,e){let lo=D,hi=2n*D;while(hi-lo>1){const m=(lo+hi)>>1n;if(m**BigInt(e)<=D**BigInt(e)<<(3n*BigInt(h)))lo=m;else hi=m;}return lo;}
function f(x,y){return D**4n+x*D**3n+x*y*D**2n+x*x*y*D+x*x*y*y;}
let cores=[];
for(let p=0;p<=27;p++)for(let q=0;q<=23;q++)for(let e=0;e<=69;e++)if(Math.max(2*p,2*q,p+q+19)<=e&&e<=Math.min(3*p,3*q)){
 const x=lb(e-2*p,e),y=lb(e-2*q,e);if(BigInt(q)*D**4n>=f(x,y)&&BigInt(p)*D**4n>=f(y,x))cores.push([p,q,e]);}
const exp=[[24,23,66],[25,23,67],[26,23,68],[26,23,69],[27,23,69]];
if(JSON.stringify(cores)!==JSON.stringify(exp))throw cores;
const moments=[3*(120+392)-60,3*(118+392)-40,8*23+21*17];
if(moments[0]<=22*66||moments[1]<=22*67||moments[2]<=23**2)throw moments;
const deficientEndpointMixed=[0,1].map(k=>[k,44-5*k,2*(22-Math.max(0,48-k-44))+k*(2-k)]);
if(deficientEndpointMixed[0][1]<=deficientEndpointMixed[0][2]||deficientEndpointMixed[1][1]!==deficientEndpointMixed[1][2])throw deficientEndpointMixed;
function prof(q,ds,test){let out=[];for(let a=0;a<=q;a++)for(let b=0;b<=q-a;b++)for(let c=0;c<=q-a-b;c++){const d=q-a-b-c;if(b+2*c+3*d===ds&&test(a,b,c,d))out.push([a,b,c,d]);}return out;}
const almost=prof(22,20,(a,b,c,d)=>c+3*d<=3).map(p=>{
 let states=0,min=999;const Dmax=3-p[2]-3*p[3];
 for(let z=0;z<81;z++){
  let row=[],r=z;for(let j=0;j<4;j++){row.push(r%3);r=Math.floor(r/3);}
  if(row.reduce((a,b)=>a+b)>Dmax)continue;
  if(Array.from({length:3},(_,i)=>row.filter(x=>x===i).length).some((x,i)=>x>p[i]))continue;
  states++;
  const need=[row.slice(0,2),row.slice(2)].reduce((s,R)=>s+R.filter(c=>c===0).length*Math.max(0,2-R[0]-R[1]),0);
  min=Math.min(need,min);
 }
 if(min<=p[2])throw [p,min];return [p,Dmax,states,min];
});
const pure=prof(23,24,(a,b,c,d)=>c>=2*a);
if(JSON.stringify(pure)!=="[[0,22,1,0],[1,20,2,0]]")throw pure;
const extra=prof(24,18,(a,b,c,d)=>b+c>=18);
if(JSON.stringify(extra)!=="[[6,18,0,0]]")throw extra;
console.log(JSON.stringify({cores,moments,deficientEndpointMixed,almost,pure,extra}));
