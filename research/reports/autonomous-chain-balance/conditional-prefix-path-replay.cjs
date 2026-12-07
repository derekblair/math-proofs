"use strict";
const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
function closure(p){p=p.slice();for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]&(1<<i))p[j]|=p[i];return p}
function ideal(p,s){return p.every((a,j)=>!(s&(1<<j))||(a&~s)===0)}
function counts(p){let m=p.length,all=(1<<m)-1,E=Array(1<<m).fill(0n);E[0]=1n;for(let s=1;s<=all;s++)for(let j=0;j<m;j++)if((s&(1<<j))&&(p[j]&s)===0)E[s]+=E[s^(1<<j)];return E}
function tails(p,U,E){let m=p.length,all=(1<<m)-1,H=Array.from({length:1<<m},()=>Array(m+2).fill(0n));for(let s=all;s>=0;s--){H[s][1]=E[all^s];for(let j=0;j<m;j++)if(!(U&(1<<j))&&!(s&(1<<j))&&(p[j]&~s)===0){let t=s|(1<<j);for(let i=1;i<=m;i++)H[s][i+1]+=H[t][i]}}return H}
let seed=0xb3e44d01;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let fixtures=0,oneStep=0,strict=0,nested=0,matched=0,routes=0,conditional=0,unconditional=0;
function check(p,U,doNested){
 p=closure(p);let m=p.length,all=(1<<m)-1,E=counts(p),H=tails(p,U,E),mins=p.map((x,i)=>x===0&&!(U&(1<<i))?i:-1).filter(i=>i>=0);
 for(let x of mins)for(let y of mins){if(x===y)continue;let X=1<<x,Y=1<<y;
   for(let k=1;k<=m;k++){let a=H[0][k+1],b=H[X][k+1];if(!a||!b)continue;
    let l=a*H[X|Y][k],r=b*H[Y][k];if(l<r)throw Error("conditional first hazard failed");if(l>r)strict++;oneStep++;
   }
 }
 if(doNested){
  const ideals=[];for(let I=0;I<=all;I++)if(ideal(p,I))ideals.push(I);
  for(let t=0;t<30;t++){
    let I=ideals[rnd(ideals.length)],candidates=ideals.filter(J=>(I&~J)===0&&J!==all);
    if(!candidates.length)continue;let J=candidates[rnd(candidates.length)],d=pop(J)-pop(I);
    if(!d)continue;let horizon=rnd(m-pop(J)+1);
    if(horizon>0&&((J&~I)&U))continue;
    let D1=horizon?H[I][horizon+1]:E[all^I],D2=horizon?H[J][horizon+1]:E[all^J];if(!D1||!D2)continue;
    let a=[],b=[];
    for(let y=0;y<m;y++){
     let Y=1<<y;if(horizon&&(U&Y))continue;
     if(!(I&Y)&&!(p[y]&~I))a.push({y,w:(horizon?H[I|Y][horizon]:E[all^(I|Y)])*D2});
     if(!(J&Y)&&!(p[y]&~J))b.push({y,w:(horizon?H[J|Y][horizon]:E[all^(J|Y)])*D1});
    }
    let scale=D1*D2;if(a.reduce((s,z)=>s+z.w,0n)!==scale||b.reduce((s,z)=>s+z.w,0n)!==scale)throw Error("marginal totals");
    const origA=a.map(z=>z.w),origB=b.map(z=>z.w),usedA=a.map(()=>0n),usedB=b.map(()=>0n);
    function couple(i,j,w){if(!w)return;let I1=I|(1<<a[i].y),J1=J|(1<<b[j].y);if((I1&~J1)||!ideal(p,I1)||!ideal(p,J1))throw Error("nested destination");usedA[i]+=w;usedB[j]+=w;a[i].w-=w;b[j].w-=w;routes++;}
    for(let i=0;i<a.length;i++)if(!(J&(1<<a[i].y))){let j=b.findIndex(z=>z.y===a[i].y);if(!a[i].w)continue;if(j<0||b[j].w<a[i].w)throw Error("retained choice dominance");let w=a[i].w;couple(i,j,w);matched++}
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)if(a[i].w&&b[j].w){if(!(J&(1<<a[i].y)))throw Error("unmatched label");couple(i,j,a[i].w<b[j].w?a[i].w:b[j].w)}
    if(a.some((z,i)=>z.w!==0n||usedA[i]!==origA[i])||b.some((z,j)=>z.w!==0n||usedB[j]!==origB[j]))throw Error("coupling marginals");
    nested++;if(horizon)conditional++;else unconditional++;
  }
 }
 fixtures++;
}
for(let m=2;m<=5;m++){let edges=[];for(let j=1;j<m;j++)for(let i=0;i<j;i++)edges.push([i,j]);for(let mask=0;mask<1<<edges.length;mask++){let p=Array(m).fill(0);edges.forEach(([i,j],k)=>{if(mask&(1<<k))p[j]|=1<<i});for(let U=0;U<1<<m;U++)check(p,U,false)}}
for(let tr=0;tr<12000;tr++){let m=3+rnd(9),p=Array(m).fill(0),den=rnd(70),U=rnd(1<<m);for(let j=1;j<m;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;check(p,U,true)}
console.log({fixtures,oneStep,strict,nested,conditional,unconditional,matched,routes});
