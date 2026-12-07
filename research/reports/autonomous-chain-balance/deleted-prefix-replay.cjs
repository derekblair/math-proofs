"use strict";
const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
function closure(p){p=p.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]&(1<<i))p[j]|=p[i];return p}
function ideal(p,s,base){return p.every((a,j)=>!(s&(1<<j))||((a&base)&~s)===0)}
function extCounts(p){let m=p.length,all=(1<<m)-1,E=Array(1<<m).fill(0n);E[0]=1n;for(let s=1;s<=all;s++)for(let j=0;j<m;j++)if((s&(1<<j))&&(p[j]&s)===0)E[s]+=E[s^(1<<j)];return E}
function tails(p,U,E){let m=p.length,all=(1<<m)-1,H=Array.from({length:1<<m},()=>Array(m+2).fill(0n));for(let s=all;s>=0;s--){H[s][1]=E[all^s];for(let j=0;j<m;j++)if(!(U&(1<<j))&&!(s&(1<<j))&&(p[j]&~s)===0){let t=s|(1<<j);for(let i=1;i<=m;i++)H[s][i+1]+=H[t][i]}}return H}
let seed=0x221234;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let hazardTests=0,strictHazard=0,fixtures=0;
function checkHazard(p,U){p=closure(p);let m=p.length,all=(1<<m)-1,E=extCounts(p),H=tails(p,U,E),full=H[0];for(let I=1;I<=all;I++){if(I&U||!ideal(p,I,all))continue;let R=H[I],d=pop(I);for(let i=1;i<=m;i++){if(!R[i]||!full[i])continue;let q=m-i+1;
  let l=BigInt(q-d)*(R[i]-R[i+1])*full[i],r=BigInt(q)*(full[i]-full[i+1])*R[i];
  if(l<r)throw Error(JSON.stringify({hazard:true,p,U,I,i,l:String(l),r:String(r)}));
  if(l>r)strictHazard++;hazardTests++;
}}fixtures++}
for(let m=2;m<=5;m++){let edges=[];for(let j=1;j<m;j++)for(let i=0;i<j;i++)edges.push([i,j]);for(let mask=0;mask<1<<edges.length;mask++){let p=Array(m).fill(0);edges.forEach(([i,j],k)=>{if(mask&(1<<k))p[j]|=1<<i});for(let U=1;U<1<<m;U++)checkHazard(p,U)}}
for(let tr=0;tr<7000;tr++){let m=3+rnd(10),d=rnd(70),p=Array(m).fill(0),U=1+rnd((1<<m)-1);for(let j=1;j<m;j++)for(let i=0;i<j;i++)if(rnd(100)<d)p[j]|=1<<i;checkHazard(p,U)}
console.log("scaled hazard", {fixtures,hazardTests,strictHazard});
let pairs=0,rateChecks=0,endpointChecks=0,marginalChecks=0,mixedChecks=0;
function checkCouplings(p,U,x){p=closure(p);let m=p.length,all=(1<<m)-1,X=1<<x,E=extCounts(p);
function last(s,a){let bit=1<<a;return (s&bit)&&!p.some((z,j)=>(s&(1<<j))&&(z&bit))?E[s^bit]:0n}
function first(s,b){let bit=1<<b;return (s&bit)&&!(p[b]&s)?E[s^bit]:0n}
for(let I=1;I<=all;I++){
 if((I&U)||!ideal(p,I,all))continue;
 for(let d=0;d<m;d++){
  let D=1<<d;if((I&D)||(U&D))continue;let J=I|D;if(!(J&X)||!ideal(p,J,all))continue;
  let B=J^X,S=all^I,T=all^J,pn=pop(I);if(!pn)continue;
  let A1=E[I]*E[S],A2=E[B]*E[T],scale=A1*A2;
  let aList=[],bList=[];for(let a=0;a<m;a++)if(I&(1<<a))aList.push(a);for(let b=0;b<m;b++)if((T&(1<<b))&&!(U&(1<<b)))bList.push(b);
  for(let a of aList){if(last(I,a)*E[B]<last(B,a)*E[I])throw Error("last ordering");endpointChecks++}
  for(let b=0;b<m;b++)if(T&(1<<b)){if(first(T,b)*E[S]<first(S,b)*E[T])throw Error("first ordering");endpointChecks++}
  if(I&X)for(let a of aList){if(a===x||last(I,a)===0n)continue;let A=1<<a,C=I^X;
    if(BigInt(pn-1)*E[I]*E[C^A]>BigInt(pn)*E[C]*E[I^A])throw Error("mixed endpoint");mixedChecks++;
  }
  let rate1=(a,b)=>{let Z=(I^(1<<a))|(1<<b);return (I&(1<<a))&&(S&(1<<b))&&!(U&(1<<b))&&ideal(p,Z,all)?last(I,a)*first(S,b)*A2:0n};
  let rate2=(a,b)=>{let Z=(B^(1<<a))|(1<<b);return (B&(1<<a))&&(T&(1<<b))&&!(U&(1<<b))&&ideal(p,Z,all^X)?last(B,a)*first(T,b)*A1:0n};
  let remR=aList.map(a=>rate1(a,d)),remS=bList.map(b=>rate2(d,b)),sum1=new Map(),sum2=new Map();
  const add=(map,key,w)=>map.set(key,(map.get(key)||0n)+w);
  function move(i,j,w){if(w<0n)throw Error("negative rate");if(!w)return;
    if((i&~j)||!(j&X)||pop(i)!==pn||pop(j)!==pn+1||!ideal(p,i,all)||!ideal(p,j,all)||(i&U)||(j&U))throw Error("invalid destination");
    if(i!==I)add(sum1,i,w);if(j!==J)add(sum2,j,w);
  }
  for(let ai=0;ai<aList.length;ai++)for(let bi=0;bi<bList.length;bi++){
    let a=aList[ai],b=bList[bi],A=1<<a,C=1<<b,r=rate1(a,b),t=rate2(a,b),m0=r<t?r:t;
    move((I^A)|C,(J^A)|C,m0);move((I^A)|C,(J^D)|C,r-m0);move((I^A)|D,(J^A)|C,t-m0);
    remS[bi]-=r-m0;remR[ai]-=t-m0;rateChecks++;
  }
  for(let ai=0;ai<aList.length;ai++)move((I^(1<<aList[ai]))|D,J,remR[ai]);
  for(let bi=0;bi<bList.length;bi++)move(I,(J^D)|(1<<bList[bi]),remS[bi]);
  for(let a of aList){for(let b of [...bList,d]){let target=(I^(1<<a))|(1<<b);if((sum1.get(target)||0n)!==rate1(a,b))throw Error("lower marginal");marginalChecks++}}
  for(let a=0;a<m;a++)if(B&(1<<a))for(let b of bList){let target=(J^(1<<a))|(1<<b);if((sum2.get(target)||0n)!==rate2(a,b))throw Error("upper marginal");marginalChecks++}
  if([...sum1.values()].reduce((a,b)=>a+b,0n)>scale||[...sum2.values()].reduce((a,b)=>a+b,0n)>scale)throw Error("exit rate");
  pairs++;
 }
}}
seed=0x22bcaf19;
let couplFixtures=0;
for(let tr=0;tr<4000;tr++){let m=3+rnd(6),p=Array(m).fill(0),density=rnd(80),U=1+rnd((1<<m)-1);for(let j=1;j<m;j++)for(let i=0;i<j;i++)if(rnd(100)<density)p[j]|=1<<i;let mins=p.map((a,i)=>!a&&!(U&(1<<i))?i:-1).filter(i=>i>=0);for(let x of mins)checkCouplings(p,U,x);couplFixtures++}
console.log("explicit rate coupling", {couplFixtures,pairs,rateChecks,endpointChecks,marginalChecks,mixedChecks});
