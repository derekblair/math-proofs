'use strict';
const g=[270,266,264,261,259,258,258,259,259], gap=[27,16,9,3,0,0,3,9,16],phi=[67,49,35,22,12,5,1,0,0];
const assert=require('node:assert/strict');
const total=[];
function types(x,maxh,minh){const out=[];for(let h=minh;h<=maxh;h++)for(let a=3;a<=11;a++){let b=15-h-a;if(b<3||b>11||gap[a-3]>x)continue;out.push([h,a,b,gap[a-3],gap[b-3]]);}return out;}
for(const carried of [494,495])for(let B=carried===494?4:1;B<=(carried===494?5:3);B++)for(let da=1;da<=(carried===494?B-1:B);da++){
 const db=B-da,extra=1005-2*carried-12-B,eB=carried-247,W=types(7*da-1,3+extra,3),M=types(7*da-1,extra,0).filter(x=>x.join()!=[0,7,8,0,0].join()&&x.join()!=[0,8,7,0,0].join());
 let count=0,models=[],remains=0; 
 function process(w,m){
  const totalH=w.concat(m).reduce((x,v)=>x+v[0],0);
  const extraM=m.reduce((x,v)=>x+v[0],0);
  const ord=[1,2].map(j=>m.map(v=>11-v[j]).sort((a,b)=>b-a));
  let cL=0,cS=0;const cWD=[];
  for(const wi of w){
   let l=4,s=4;
   for(const [j,du,e] of [[1,da,247],[2,db,eB]]){
    const d=wi[j], req=g[d-3]-e;
    let maxU=-1,maxS=-1;
    for(let u=0;u<=d;u++){
     const dsum=ord[j-1].slice(0,d-u).reduce((x,y)=>x+y,0);
     if(dsum+(u?du:0)>=req){
      maxU=u;maxS=Math.max(maxS,u);
     }
    }
    // At most u saturated U neighbors forces their contribution 0, reserving a
    // nonsaturated neighbor only when some U incidence remains after the u slots.
    maxS=-1;
    for(let u=0;u<=d;u++)for(let sat=0;sat<=u;sat++){
      const dsum=ord[j-1].slice(0,d-u).reduce((x,y)=>x+y,0);
      if(dsum+(u>sat?du:0)>=req)maxS=Math.max(maxS,sat);
    }
    if(maxU<0)return;
    l=Math.min(l,maxU);s=Math.min(s,maxS);
   }
   cL+=l;cS+=s;cWD.push([l,s]);
  }
  count++;
  const maxC=76+cL+B;
  let ok=false;
  const worstPosJ2=carried===494&&B===5?1:0;
  for(let s2=0;s2<=Math.floor(cS/2);s2++){
   // Saturated j=2 sees two wings and all B unmarked deficiency.
   const nonWingThree=Math.floor((8*B+2*worstPosJ2+4*extraM-(carried===494?4:B)*s2)/(carried===494?3:2));
   const minFour=Math.max(0,30-B-cS+s2-nonWingThree);
   if(90-s2-worstPosJ2+minFour<=maxC){ok=true;break;}
  } 
  if(ok){remains++;if(models.length<10)models.push([w.map(x=>x.slice(0,3)),m.filter(x=>x[3]||x[4]||x[0]).map(x=>x.slice(0,3)),cWD,maxC]);}
 }
 function ord(start,h,g1,g2,as,bs,w,ms){
   if(h===0){
    const left=19-ms.length,a8=164+da-as-7*left;
    if(a8>=0&&a8<=left&&bs+8*left-a8===2*eB-330+db)process(w,ms.concat(Array.from({length:left},(_,i)=>i<a8?[0,8,7,0,0]:[0,7,8,0,0])));
   }
   if(ms.length>=19)return;
   for(let i=start;i<M.length;i++){
    const [hh,a,b,d1,d2]=M[i];if(hh>h||d1>g1||d2>g2)continue;
    if(hh+d1+d2===0)continue;
    ord(i,h-hh,g1-d1,g2-d2,as+a,bs+b,w,ms.concat([M[i]]));
   }
 }
 function wings(start,remain,g1,g2,as,bs,w){
  if(w.length===4){ord(0,remain,g1,g2,as,bs,w,[]);return;}
  for(let i=start;i<W.length;i++){
   const [h,a,b,d1,d2]=W[i];if(h-3>remain||d1>g1||d2>g2)continue;
   wings(i,remain-(h-3),g1-d1,g2-d2,as+a,bs+b,w.concat([W[i]])); 
  }
 }
 wings(0,extra,7*da-1,47*eB-11610+7*db,0,0,[]);
 total.push([carried,B,da,db,count,remains,models]);
}
assert.deepEqual(total.map(row=>row.slice(0,6)),[[494,4,1,3,0,0],[494,4,2,2,1,0],[494,4,3,1,0,0],[494,5,1,4,1,0],[494,5,2,3,2,1],[494,5,3,2,2,1],[494,5,4,1,1,0],[495,1,1,0,82,0],[495,2,1,1,31,0],[495,2,2,0,163,0],[495,3,1,2,10,0],[495,3,2,1,47,0],[495,3,3,0,130,0]]);
for(const row of total.filter(v=>v[5]))assert.deepEqual(row[6],[[[[3,6,6],[3,6,6],[3,6,6],[3,6,6]],[],[[3,2],[3,2],[3,2],[3,2]],93]]);
for(let p=1;p<=5;p++)for(let j2=0;j2<=4;j2++){
 const C=89-j2+Math.max(0,30-p-8+j2-Math.floor((42-4*j2)/3));
 if(C<=93)assert(p>=4&&j2===0);
}
for(let t=0;t<=4;t++)assert(89+(30-5)-(8-t)-14>89+t);
console.log(JSON.stringify(total));
console.log('STRONG-J4-R53-PROFILES-PASS');
