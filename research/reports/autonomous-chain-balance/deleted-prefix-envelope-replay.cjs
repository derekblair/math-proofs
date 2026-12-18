"use strict";
const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
function rankHist(p,v,u){
 const Q=p.map((a,i)=>i).filter(i=>i!==v&&i!==u),m=Q.length,all=(1<<m)-1,pre=Q.map(i=>Q.reduce((z,j,k)=>z|((p[i]&(1<<j))?(1<<k):0),0));
 let V=0,U=0;Q.forEach((i,k)=>{if(p[i]&(1<<v))V|=1<<k;if(p[i]&(1<<u))U|=1<<k});
 const comp=Array(1<<m).fill(0n),ways=Array(1<<m).fill(0n),hist=Array((1<<m)*(m+2)).fill(0n);
 comp[all]=1n;for(let s=all-1;s>=0;s--)for(let j=0;j<m;j++)if(!(s&(1<<j))&&(pre[j]&~s)===0)comp[s]+=comp[s|(1<<j)];
 let kH=Array(m+2).fill(0n),lH=Array(m+2).fill(0n);ways[0]=1n;
 for(let s=0;s<=all;s++){if(!ways[s])continue;let rank=pop(s)+1;
   if(s===all){if(U===0){kH[rank]+=ways[s];for(let j=1;j<rank;j++)lH[rank-j]+=hist[s*(m+2)+j];if(V===0)lH[0]+=ways[s]}continue}
   for(let j=0;j<m;j++){let bit=1<<j;if((s&bit)||(pre[j]&~s))continue;let t=s|bit;ways[t]+=ways[s];
     if(!(s&U)&&((bit&U)!==0)){kH[rank]+=ways[s]*comp[t];if(!(s&V))lH[0]+=ways[s]*comp[t];else for(let a=1;a<rank;a++)lH[rank-a]+=hist[s*(m+2)+a]*comp[t];}
     else if(!(t&U)){if(!(s&V)&&(bit&V))hist[t*(m+2)+rank]+=ways[s];else if(s&V)for(let a=1;a<rank;a++)hist[t*(m+2)+a]+=hist[s*(m+2)+a];}
   }
 }
 if(kH.reduce((a,b)=>a+b,0n)!==comp[0]||lH.reduce((a,b)=>a+b,0n)!==comp[0])throw Error("hist totals");
 return {kH,lH};
}
const total=(h,t)=>h.reduce((s,c,i)=>s+c*BigInt(Math.max(i-t,0)),0n);

function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function rat(a,b){let d=gcd(a,b);return [a/d,b/d]}
function add([a,b],[c,d]){return rat(a*d+c*b,b*d)}
function mul([a,b],[c,d]){return rat(a*c,b*d)}
function envelope(kH,m){
  if(kH[m+1]>0n)return [1n,BigInt(m)]; // K sentinel means empty U, use max L bound
  if(m<=1)return [1n,0n];
  let G=[1n,1n],s1=[0n,1n],s2=[0n,1n];
  for(let i=1;i<=m-1;i++){s1=add(s1,G);s2=add(s2,mul(G,[BigInt(2*i-1),1n]));
    let h=kH.slice(i).reduce((a,b)=>a+b,0n),hn=kH.slice(i+1).reduce((a,b)=>a+b,0n),q=BigInt(m-i+1);
    let num=q*hn-h;
    if(!h||num<=0n)break;
    G=mul(G,rat(num,(q-1n)*h))
  }
  return rat(s2[1]*s1[0],s2[0]*s1[1]);
}
const moment=(h,p)=>h.reduce((s,c,i)=>s+c*BigInt(i)**BigInt(p),0n);
let fixtures=0,pairs=0,oldCert=0,newCert=0,additional=0,lessLikely=0,oldLess=0,strictBound=0,example=null,additionalNear=0;
function check(p,v,u){
 let n=p.length,N=BigInt(n-1),m=n-2,{kH,lH}=rankHist(p,v,u),rev=rankHist(p,u,v),D=kH.reduce((a,b)=>a+b,0n);
 let K=moment(kH,1),K2=moment(kH,2)+K,L=moment(lH,1),L2=moment(lH,2)+L,J=moment(rev.kH,1),M=K-L,EE=moment(rev.lH,1),B2=moment(rev.kH,2)+J-(moment(rev.lH,2)+EE),A2=K2-L2;
 let [s1,s2]=envelope(kH,m);
 if(L2*s1>L*(s1+s2))throw Error("envelope invalid");
 let old=N*D*K2>(N+1n)*K*J,newC=N*D*(K2*s1-L*(s1+s2))>(N+1n)*J*M*s1;
 if(old&&!newC)throw Error("old not included");
 if(newC&&B2>=2n*A2)throw Error("bad certificate");
 if(old)oldCert++;if(newC)newCert++;if(newC&&!old){additional++;if(J>K)lessLikely++;if(40n*J>41n*K)additionalNear++;if(!example)example={p,v,u,K:String(K),J:String(J),L:String(L),D:String(D),kH:kH.map(String),L2:String(L2),A2:String(A2),B2:String(B2),s1:String(s1),s2:String(s2)};}
 if(old&&J>K)oldLess++;if(K2*s1-L*(s1+s2)>0n&& K*(K2*s1-L*(s1+s2))>M*K2*s1)strictBound++;
 pairs++;
}
let seed=0x5dee109f;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
for(let tr=0;tr<10000;tr++){let n=3+rnd(9),p=Array(n).fill(0),d=5+rnd(70);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<d)p[j]|=1<<i;let mins=p.map((a,i)=>a===0?i:-1).filter(i=>i>=0);for(let v of mins)for(let u of mins)if(v!==u)check(p,v,u);fixtures++}
console.log({fixtures,pairs,oldCert,newCert,additional,lessLikely,oldLess,strictBound,example,additionalNear});
