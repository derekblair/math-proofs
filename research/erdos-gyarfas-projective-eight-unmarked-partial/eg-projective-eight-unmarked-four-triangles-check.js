"use strict";
const hits=(l,j)=>[4,8,16].some(k=>2*l-j<=k&&k<=3*l-2*j);
const test=(v,m)=>{if(!v)throw Error(m);};
function run(){
 const allowed={};
 for(let d=9;d<=11;d++)allowed[d]=Array.from({length:9},(_,j)=>j).filter(j=>2*j<=d+4&&!hits(d,j));
 test(JSON.stringify(allowed)===JSON.stringify({9:[0,1,6],10:[0,1,2,3],11:[0,1,2,3,4,5]}),"long palette");
 for(const [l,j] of [[9,5],[10,6],[10,7],[11,6],[11,7],[11,8],[12,8]])test(hits(l,j),"short union");
 test(20+2*4<35,"square m bound");
 test(Math.floor((2+2*4)/3)<4,"square three long");
 test(Math.floor((4+2*4)/3)===4,"square four long");
 for(const [i,b] of [[2,2],[0,3]])test(12+2*i+2*b-1<21,"five-U heptagon m bound");
 test(Math.floor((2*2+2*2-2-1)/3)===1,"five-U heptagon lambda");
 test(1+3<6,"two long capacities");
 const beta=[[0,4,0],[2,4,2],[3,2,4],[4,0,6]];
 for(const [u,i,b] of beta)test(12+2*i+2*b<28,"m no large heptagon");
 test(Math.floor((2*6-9)/3)===1,"three long lambda");
 const k2=[];
 for(let B=2;B<=4;B++)for(let S=0;S<=4;S++)
  for(let x=9;x<=11;x++)for(let y=x;y<=11;y++){
   const lam=x+y-18;if(3*lam>2*B-2-S)continue;
   const P=S+lam,F=4+P+B+S+2;
   if(y>=F)continue;
   if(x===9&&y===9)continue;
   if(lam===2)test(B===4&&S===0&&F===12,"two extra degrees");
   else if(B===3)test(S===1&&F===12,"one extra, three hexagons");
   k2.push({B,S,x,y,F});
  }
 return {allowed,beta,k2};
}

console.log(JSON.stringify(run(),null,2));

