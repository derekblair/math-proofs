const S=1000, F=1998, max=Math.max,min=Math.min;
function w(a,b,c,bound){const x=max(a,b,c),z=min(a,b,c),y=a+b+c-x-z,g=x*y+z*(x+y);return x*y>=z*(x+y)?x+y<=bound:g*g<=4*x*y*z*bound;}
function hi(a,b,t){return w(a,b,t,F-S+t)&&w(a,b,S,F);}
const cuts=Array.from({length:29},(_,i)=>100+25*i), first=new Map();
function cut(a,b){const q=a*S+b;if(first.has(q))return first.get(q);const v=cuts.find(t=>hi(a,b,t))??1000;first.set(q,v);return v;}
let cases=[0,0,0,0,0,0], count=0, failed=[];
for(let a0=180;a0<607;a0+=5)for(let b0=180;b0<668;b0+=5)for(let c0=b0;c0<668;c0+=5){
 const a=min(607,a0+5),b=min(668,b0+5),c=min(668,c0+5),ha=S-a0,hb=S-b0,hc=S-c0;
 const B=min(a,hb),C=min(a,hc), pin=(x,y,z)=>w(x,y,z,F-S+a0);
 count++;
 let d=0;
 // At a fixed degree beta, charge 1-beta+W(beta,beta,1-r_D).
 // For beta<=.607 and eta=1-r_D>=.82, the exact formula is increasing in beta,
 // so cancel beta analytically before evaluating the D threshold; don't pay interval twice.
 while(d<180 && (S+S-d)*4*(S-d) + a*a > F*4*(S-d))d++;
 if(1*S+2*a+b+c<=F){cases[0]++;continue;}
 if(S+2*a+b+2*d<=F){cases[1]++;continue;}
 outer: {
  for(const t of cuts){const eta=min(S,a+t);
   if(S+t<=F && S+a-a0+eta<=F && S+a-a0+B<=F && pin(B,C,eta)&&hi(hb,hc,t)){cases[2]++;break outer;}}
  for(const t of cuts){if(S+b+t+d>F)continue;const Ht=min(S-t,B+b);
   if(!pin(B,C,Ht))continue;
   for(const u of cuts){if(S+c+u+d>F||S+b+d+t+u>F||2*S+d-a0>F)continue;
    const Hu=min(S-u,C+c);
    if(pin(B,C,Hu) && (pin(B,Ht,Hu)||pin(C,Ht,Hu))){cases[3]++;break outer;}
   }}
  const ta=cut(hb,hc),tb=cut(ha,hc),tc=cut(ha,hb);
  if(ta<S && tb<S && tc<S){
   if(S+2*d+ta+tb+tc<=F){cases[4]++;break outer;}
   // Reachability option under separate identical dyadic filtering of r_D.
   // Conservatively pay no pin count discount from r_D here.
   const ra=min(ha,d+ta),rb=min(hb,d+tb),rc=min(hc,d+tc);
   if(S+max(ta,tb,tc)<=F && w(ra,rb,rc,F-S) && ra+rb<=F-S && ra+rc<=F-S && rb+rc<=F-S){cases[5]++;break outer;}
  }
  failed.push([a0,b0,c0,d]);}
}
if(count!==417186||cases.join()!=="6552,107259,272043,31332,0,0"||failed.length)throw Error("outward cube coverage");
console.log(JSON.stringify({caseCounts:cases,boxes:count,fails:failed.length,first:failed.slice(0,30)}));
