const S=1000,F=1998,max=Math.max,min=Math.min;
function W(a,b,c,B){const x=max(a,b,c),z=min(a,b,c),y=a+b+c-x-z,g=x*y+z*(x+y);return x*y>=z*(x+y)?x+y<=B:g*g<=4*x*y*z*B;}
const cuts=Array.from({length:37},(_,i)=>50+25*i),hi=(a,b,t)=>W(a,b,t,F-S+t)&&W(a,b,S,F);
let bins=[0,0,0,0],fl=[],num=0;
for(let a0=180;a0<607;a0+=5)for(let b0=a0;b0<607;b0+=5)for(let c0=0;c0<180;c0+=5){
 const a=min(607,a0+5),b=min(607,b0+5),c=min(180,c0+5),ha=S-a0,hb=S-b0;let d=0;num++;
 while(d<180&&(S+S-d)*4*(S-d)+c*c>F*4*(S-d))d++;
 if(3*S-a0-b0<=F){bins[2]++;continue;}
 if(S+c+a+b+2*d<=F){bins[0]++;continue;}
 if(cuts.some(t=>2*S+c-t<=F && S+c+a+c+2*d+t<=F && hi(ha,hb,t))){bins[1]++;continue;}
 let goodShort=false;
 for(const y of cuts){if(2*S+c-y>F||!hi(ha,hb,y))continue;
  for(const x of cuts){if(S+2*c+x+y>F||x+y>S)continue;
    if(W(ha,hb,x+y,F-S+x)&&W(ha,hb,S,F-y))goodShort=true;
  }
 }
 if(goodShort){bins[3]++;continue;}
 fl.push([a0,b0,c0,d]);}
if(num!==134676||bins.join()!=="93848,23471,16632,725"||fl.length)throw Error(JSON.stringify(fl.slice(0,3)));console.log(JSON.stringify({bins,num,fail:fl.length}));
