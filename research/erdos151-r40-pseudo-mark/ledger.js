'use strict';
const a=require('node:assert/strict');
const caps=[0,0,1,1,2,3,4,4];
const two=(t,d)=>Math.floor((t-d-5)/3)+caps[d]+3;
const ordinary=(t,m,lo,hi)=>{a(m+Math.floor((t-5)/3)+3<=160);for(let d=lo;d<=hi;d++)a(m+two(t,d)<=160);};
const by={};
for(const [E,m] of [[325,146],[325,147],[325,148],[326,147],[326,148]]){
 const Q=360-2*(E-m),L=296-2*m,t=E-2*m;
 const key=[E,m];by[key]=0;
 for(let hz=0;hz<=3;hz++)for(let A=0;A<=3;A++)for(let C=0;C<=3;C++){
  const H=A+C+hz;
  if(H>3||169+8*H>24*E-7600||2*E>655-H||A>L||C+1+hz>Q)continue;
  const U=L-A-(Q-1-hz-C);
  if(U<0)continue;
  a(60+A-C+3-hz+U===2*t);
  by[key]++;
  if(E===325&&m===148)a.fail('impossible option');
  if(E===326&&m===148){a(U===0&&A===0);a(t-(8-H-1)<=26);ordinary(t,m,7,6);}
  if(E===326&&m===147){a(U<=2&&hz<=1&&C<=1);a(t-(5+(3-hz)-1)<=26);ordinary(t,m,4,4);}
  if(E===325&&m===147){a(U<=2&&A<=2);ordinary(t,m,2,7);}
  if(E===325&&m===146){
   a(U<=4&&hz+C<=1);a(t-(8+3-hz-1)<=26);ordinary(t,m,4,7);
   if(U===4){a(A===0&&hz+C===1);a(t-(4+4+(3-hz)-3)<=26);ordinary(t,m,4,5);}
  }
 }
}
a.deepEqual(by,{'325,146':10,'325,147':12,'325,148':0,'326,147':8,'326,148':4});
for(const [m,t,x] of [[145,34,5],[146,32,1]]){
 a(t===324-2*m&&t-Math.floor((74+Math.floor(x*x/4))/3)>=8);
}
a(5+655-2*327<334-327);
a.equal(53+655-2*327,54);
console.log(JSON.stringify(by));
console.log('R40-PSEUDO-MARK-LEDGER-PASS');
