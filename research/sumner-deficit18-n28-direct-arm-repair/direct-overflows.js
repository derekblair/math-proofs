
"use strict";
const assert=require('node:assert/strict');
const modes=[];
const a=10,H=53;
const ov=[];
for(let b=1;b<16;b++)for(let i=1;b+i<=16;i++){
 const u=b<3?b:2*b-2;
 const d=u-b+Math.ceil(i/2);
 if(d>a)ov.push({b,i,d,t:16-b-i,U:u});
}
for(const w of ov){
 const loc=['p+','v-','v+'];
 for(let j=1;j<w.i;j++)loc.push("x"+j+"+","x"+j+"-");
 const options=[];
 for(const where of loc)for(let z=1;z<=w.t;z++)options.push({where,z});
 function rec(t,lo,arr){
  if(!t){
   let r=1,vIn=0,vOut=0,inside=0;
   for(const {where,z} of arr){
    const cap=z===3?4:z;
    if(where==='p+')r+=cap;
    else if(where==='v-')vIn+=cap;
    else if(where==='v+')vOut+=cap;
    else inside+=z;
   }
   let ii=w.i;
   if(w.b===14&&ii===1&&vIn===1){ii=2;vIn=0;}
   const o0=inside?(ii===5?6:(2*(ii-1+inside)-2 || 1)):ii-1;
   if(inside&&ii===5)assert(inside===1);
   const C=w.U+ii+vIn+inside;
   modes.push({...w,ii,r,vIn,vOut,inside,o0,C,arr:[...arr]});return;
  }
  for(let j=lo;j<options.length;j++)if(options[j].z<=t){
   arr.push(options[j]);rec(t-options[j].z,j,arr);arr.pop();
  }
 }
 rec(w.t,0,[]);
}
function allocation(w,m,x,q,o,s){
 for(let u=0;u<=Math.min(a,q);u++)for(let z=0;z<=Math.min(w.r,x-q);z++)
  if(u+z+s<=x&&a-u<=m-1-o&&w.o0+w.r-z<=o&&w.C+a-u+w.r-z<=m)return true;
 return false;
}
const trim = [];let adaptiveRows=0,boundary=0,middle=0,large=0,codeQ=0,codeO=0,minGap=Infinity,minBound=Infinity, allocations=0;
const groups=Object.fromEntries(ov.map(k=>[[k.b,k.i].join(','),0]));for(const w of modes)groups[[w.b,w.i].join(',')]++;
assert.deepEqual(ov.map(w=>[w.b,w.i,w.d,w.t]),[[9,7,11,0],[10,5,11,1],[10,6,11,0],[11,3,11,2],[11,4,11,1],[11,5,12,0],[12,1,11,3],[12,2,11,2],[12,3,12,1],[12,4,12,0],[13,1,12,2],[13,2,12,1],[13,3,13,0],[14,1,13,1],[14,2,13,0],[15,1,14,0]]);
assert.equal(modes.length,128);
// The only local order-5 auxiliary trees: a prescribed directed path on
// four vertices plus one signed pendant vertex. Verify them in all hosts6.
function capSix(){
 const h=6, edge=Array.from({length:h},()=>Array(h).fill(-1));
 let ec=0;for(let i=0;i<h;i++)for(let j=i+1;j<h;j++)edge[i][j]=edge[j][i]=ec++;
 for(let at=0;at<4;at++)for(const sign of [0,1]){
  const arcs=[[0,1],[1,2],[2,3],sign?[at,4]:[4,at]];
  const possible=new Uint8Array(1<<ec), f=[];
  function visit(i,used){
   if(i===5){
    let mask=0,data=0;
    for(const [u,v] of arcs){const a=f[u],b=f[v],bit=1<<edge[a][b];mask|=bit;if(a<b)data|=bit;}
    const free=((1<<ec)-1)^mask;
    for(let r=free;;r=(r-1)&free){possible[data|r]=1;if(!r)break;}
    return;
   }
   for(let v=0;v<h;v++)if(!(used&(1<<v))){f[i]=v;visit(i+1,used|(1<<v));}
  }
  visit(0,0);assert(possible.every(Boolean),JSON.stringify({at,sign}));
 }
 return 8*(1<<ec);
}
const tiny=capSix();
const dsum=(Q,m)=>Q*m-Q*(Q-1)/2;
const tri=x=>x*(x+1)/2;
for(const w of modes)for(let Q=H-Math.max(0,2*w.vOut-1);Q<=H;Q++)for(let m=Math.ceil((Q-1)/2);m<Q;m++){
 const x=Q-1-m, s=Math.min(w.vOut,x), k=w.C+a-m;
 if(w.b===14&&m<=(w.vOut?27:28)){
  const Pmin=24+w.vOut;
  assert(Math.floor(dsum(Q,m)/(m-Pmin+1))+Math.max(0,2*w.o0-1)<m);
  if(m-w.ii<26){
   const t=(w.ii===2&&m===27)?2:1, u=2*(14-t)-2, E=m-w.ii-u;
   const K=Math.floor(dsum(Q,m)/(m-15));
   assert(E>=0&&K<=2*(E+1-t));
   assert(x>14+w.ii+w.vOut);
   assert(Pmin-14-w.vOut>=a);
  }
  trim.push([w.b,w.i,Q,m]);continue;
 }
 if(w.b===15&&m<=29){
  assert.equal(Q,53);
  const t=m===26?2:m===27?3:m===28?4:5;
  const E=m-1-(2*(15-t)-2);
  const K=Math.floor(dsum(Q,m)/(m-15));
  assert(E>=0&&K<=2*(E+1-t)&&x>16);
  if(m<29)assert(Math.floor(dsum(Q,m)/(m-24))<m);
  else assert(tri(x)>9*m&&x-t>=a&&x-1-15>=1);
  trim.push([w.b,w.i,Q,m]);continue;
 }
 if(m<w.C){
  assert(w.b<=13&&Q===53&&m===26&&w.C===27&&!w.vOut&&w.r===1);
  assert(m-(w.C-w.U)>=2*(w.b-1)-2);
  assert(m-w.b-w.vIn>=a&&m-w.b-w.vIn-w.ii-w.inside>0);
  trim.push([w.b,w.i,Q,m]);continue;
 }
 if(m===w.C){
  const cap=x-w.r;
  assert(cap>=10&&x>=10+w.r+s);
  const d=2*(m-cap-1)+1;assert(d>0);
  const gap=tri(x)-m*9-d*(x-9);
  assert(gap>0);
  minBound=Math.min(minBound,gap);boundary++;
  for(let q=10;q<=cap;q++)for(let o=Math.max(w.o0,q-1);o<m;o++){
   assert(allocation(w,m,x,q,o,s),JSON.stringify({w,Q,m,q,o,s}));allocations++;
  }
  continue;
 }
 if(k>0){
  let gap=tri(x)-m*(k-1)-tri(a-k)-Math.max(0,2*w.o0-1)*Math.max(0,w.o0+1-k);
  const need=Math.max(0,w.r-(m-w.C)),cap=x-need;
  if(need){
   const rmax=2*(m-cap-1)+1;assert(rmax>0);
   gap-=rmax*(x-k+1);codeQ++;
  }
  const reduceFullO=w.vOut===4&&Q===46&&m===32;
  if(reduceFullO){gap-=x-k+1;codeO++;}
  assert(gap>0);minGap=Math.min(minGap,gap);middle++;
  for(let q=k;q<=cap;q++)for(let o=Math.max(w.o0,q-1);o<m-Number(reduceFullO)&&m-1-o+q>=a;o++){
   assert(allocation(w,m,x,q,o,s),JSON.stringify({w,Q,m,q,o,s}));allocations++;
  }
 }else{
  assert(2*a-1+Math.max(0,2*(w.o0+w.r)-1)<m);large++;
  for(let q=0;q<=x;q++)for(let o=Math.max(w.o0+w.r,q-1);o<m&&m-1-o>=a;o++){
   assert(allocation(w,m,x,q,o,s),JSON.stringify({w,Q,m,q,o,s}));allocations++;
  }
 }
}
console.log(JSON.stringify({ov,modes:modes.length,groups,localOrder5HostChecks:tiny,allocationChecks:allocations,middle,boundary,large,trim:trim.length,qRestricted:codeQ,oRestricted:codeO,minGap,minBound}));
console.log("D18-N28-DIRECT-OVERFLOW-ARITHMETIC-PASS");
