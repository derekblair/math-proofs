const ok=(v,s)=>{if(!v)throw Error(s);},bit=(x,i)=>(x>>>i)&1,mod=(x,q)=>(x%q+q)%q;
let seed=419951;function R(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
function wt(x){let a=0;for(;x;x&=x-1)a++;return a}
function bin2(a,k){return (a&k)===k?1:0;}
function mul(A,B){let C=Array(A.length).fill(0);for(let i=0;i<A.length;i++)for(let j=0;j+i<A.length;j++)C[i+j]^=A[i]&B[j];return C;}
let cases=0,points=0,extras=0,mobius=0,polyLabels=0,carry=0,detector=0;
for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)for(let it=0;it<5;it++){
 let m=1+R(6),c=R(31)-15,w=Array.from({length:m},()=>R(41)-20),A=1<<a,B=1<<b,
 gate=Array.from({length:m},()=>({l:Array.from({length:a},()=>R(11)-5),r:Array.from({length:b},()=>R(11)-5),T:R(31)-15,
 side:R(2),mask:Array.from({length:Math.max(A,B)},()=>R(2))})),k=R(m+1),L=2**(1+Math.ceil(Math.log2(1+Math.abs(c)+w.reduce((a,b)=>a+Math.abs(b),0)))),M=8,r=R(L*M);
 const g=(x,y,i)=>Number(gate[i].l.reduce((s,u,j)=>s+bit(x,j)*u,0)+gate[i].r.reduce((s,u,j)=>s+bit(y,j)*u,0)>=gate[i].T),ref=(x,y,i)=>gate[i].mask[gate[i].side?y:x];
 const round=(u)=>{let flo=Math.floor(u/L),d=u-flo*L;return flo+Number(R(L)<d);},
   ww=w.map(v=>round(r*v)),pow=v=>Array.from({length:M},(_,i)=>bin2(mod(v,M),i));
 const LX=Array.from({length:A},(_,x)=>c+w.reduce((s,v,i)=>s+(gate[i].side?0:v*ref(x,0,i)),0)),
 RY=Array.from({length:B},(_,y)=>w.reduce((s,v,i)=>s+(gate[i].side?v*ref(0,y,i):0),0));
 const l=LX.map(v=>round(r*v)),rr=RY.map(v=>round(r*v));
 for(let x=0;x<A;x++)for(let y=0;y<B;y++){
  let orig=c, f=LX[x]+RY[y],T=[],h=[],newScore=l[x]+rr[y];
  let lp=pow(l[x]),rp=pow(rr[y]);
  for(let i=0;i<m;i++){let a=g(x,y,i),q=ref(x,y,i),v=w[i]*(1-2*q),u=ww[i]*(1-2*q);orig+=w[i]*a;if(a===q)continue;
    f+=v;T.push(v);h.push(u);newScore+=u;if(gate[i].side)rp=mul(rp,pow(u));else lp=mul(lp,pow(u));}
  ok(orig===f,"two-sided scores");points++;
  ok(Math.abs(newScore-r*orig/L)<=h.length+2+1e-9,"active range");carry++;
  const P=mul(lp,rp);for(let j=1;j<M;j<<=1){ok(P[j]===Number((mod(newScore,M)&j)!==0),"split generating coefficient Lucas");polyLabels++;}
  let q=0, bsum=new Map(),z=0;
  for(let u=0;u<(1<<T.length);u++){
   if(wt(u)===k+1) detector++;
   if(wt(u)>k)continue;
   const hit=LX[x]+RY[y]+T.reduce((s,c,i)=>s+bit(u,i)*c,0)===0?1:0;
   let pp=hit;for(let j=(u-1)&u;;j=(j-1)&u){ if(j===u)break;pp-=bsum.get(j)||0;if(!j)break;}
   bsum.set(u,pp);q+=pp;
  }
  if(T.length<=k){ok(q===Number(orig===0),"truncated Moebius on support");mobius++;}else extras++;
 }
 cases++;
}
let shapes=0;
for(let m=1;m<=2;m++)for(let a=0;a<1<<m;a++){
 let side=0;for(let b=0;b<1<<(3-m);b++)side+=Number(wt(a)+wt(b)>=2);
 let d=Math.min(side,(1<<(3-m))-side);
 if(m===1)ok(d===1,"one variable error1/4");
 else ok(d===(wt(a)===1?1:0),"two variable conditional");
 shapes++;
}
console.log({cases,points,extras,mobius,polyLabels,carry,detector,shapes});