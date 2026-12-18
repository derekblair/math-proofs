const S=1000,F=1998,max=Math.max,min=Math.min;
function W(a,b,c,B){const x=max(a,b,c),z=min(a,b,c),y=a+b+c-x-z,g=x*y+z*(x+y);return x*y>=z*(x+y)?x+y<=B:g*g<=4*x*y*z*B;}
const cuts=Array.from({length:29},(_,i)=>100+25*i),hi=(a,b,t)=>W(a,b,t,F-S+t)&&W(a,b,S,F);
let bins=[0,0],fl=[],num=0;
for(let a0=180;a0<607;a0+=5)for(let b0=a0;b0<607;b0+=5)for(let c0=180;c0<668;c0+=5){
 const a=min(607,a0+5),b=min(607,b0+5),c=min(668,c0+5),ha=S-a0,hb=S-b0,hc=S-c0,A=min(c,ha),B=min(c,hb),q=min(a,c);let d=0;num++;
 while(d<180&&(S+S-d)*4*(S-d)+q*q>F*4*(S-d))d++;
 if(S+min(a,b,c)+a+b+2*d<=F){bins[0]++;continue;}
 let opts=[[a0,a,hb,hc],[b0,b,ha,hc]],good=false;
 for(const [x0,x,h1,h2] of opts)for(const t of cuts){
   const e=min(S,x+t),p=min(x,h1),q=min(x,h2);
   if(S+t<=F&&W(p,q,e,F-S+x0)&&hi(h1,h2,t))good=true;
 }
 if(good){bins[1]++;continue;}
 fl.push([a0,b0,c0,d]);}
if(num!==366618||bins.join()!=="119204,247414"||fl.length)throw Error(JSON.stringify(fl.slice(0,3)));console.log(JSON.stringify({bins,num,fail:fl.length}));
