// Read the frozen orbit-378 separation JSON and independently audit both typed witnesses.
"use strict";
const fs=require("node:fs");
const data=JSON.parse(fs.readFileSync(process.argv[2]??"eg65-one-D-pure-joint-378-separation.json","utf8"));
const q=data.pairOnly.w,r=data.radiusOnly.w;
function eq(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw [a,b];}
eq(q.bag,r.bag);eq(q.groups,r.groups);eq(data.commonBags.eligible.length,1);
eq(data.commonBags.eligible[0],{bag:q.bag,R:[0,8],low:16,high:17});
function check(w){
 const G=w.groups, m=G.length, s1=Array(m).fill(0),s2=Array(m).fill(0),E=Array(m).fill(0), B=Array(m).fill(0),seenC1=[0,0,0],seenC2=[0,0,0];
 const group=(name,idx)=>G.findIndex(g=>g.name===name&&Number(g.i<0)===Number(idx>=0));
 let geometric=0,sharedZeros=0,slack=0;
 for(const Z of w.bag){
  const h=Z.map(([name,idx])=>[group(name,idx),idx>=0,name]);
  const d=h.map(([i,on,name])=>[...name].reduce((a,b)=>a+Number(b),on?2:0));
  const eps=d.reduce((a,b)=>a+b,0)-5, on=h.some(x=>x[1]);
  if(eps<0)throw "negative slack";
  slack+=eps;
  const shared=h.filter(([i])=>G[i].z===2).length;
  sharedZeros+=shared*(shared-1)/2;
  for(const [i,onPoint] of h)if(!onPoint)B[i]+=eps-Number(on);
 }
 eq(slack,3);eq(sharedZeros,1);
 for(const [i,j,mate] of w.trace){
  if(!G[i]||!G[j]||mate<0||mate>2)throw "unrecognized c1 assignment";
  s1[i]++;s1[j]++;seenC1[mate]++;
  E[i]+=G[j].w+mate;E[j]+=G[i].w+mate;
  geometric+=G[i].z*G[j].z;
 }
 for(const [i,a,b] of w.tail){
  const c=G[i].s2-a-b;if(c<0)throw "type2 overfill";
  s2[i]+=a+b+c;seenC2[0]+=c;seenC2[1]+=a;seenC2[2]+=b;
  E[i]+=a+2*b;
 }
 eq(s1,G.map(x=>x.s1));eq(s2,G.map(x=>x.s2));eq(seenC1,w.mat.c1);eq(seenC2,w.mat.c2);
 eq(seenC1[1],seenC2[0]);eq(seenC1[0]%2,0);eq(seenC2[1]%2,0);eq(seenC1[2]+seenC2[2],0);
 const need=G.slice(0,2).map((x,i)=>x.need-B[i]);eq(need,[0,8]);eq(need,w.trueR);
 return {geometric,owns:E.slice(0,2),need};
}
const P=check(q),R=check(r);
eq(P,{geometric:17,owns:[2,-2],need:[0,8]});
eq(R,{geometric:18,owns:[0,8],need:[0,8]});
console.log(JSON.stringify({pairOnly:P,radiusOnly:R,compatibleWindow:[16,17]}));
