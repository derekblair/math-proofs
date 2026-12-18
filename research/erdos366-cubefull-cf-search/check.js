"use strict";
const pow=(x,k)=>x**BigInt(k), I=BigInt;
const abs=x=>x<0n?-x:x, gcd=(a,b)=>b?gcd(b,a%b):a;
function root(n,k){if(n<0n)throw Error("negative root");let l=0n,r=1n;while(pow(r,k)<=n)r*=2n;while(r-l>1n){const m=(r+l)/2n;if(pow(m,k)<=n)l=m;else r=m;}return l;}
function ftrial(n,k){let A=1n;for(let p=2n;p*p<=n;p++){let e=0;while(n%p===0n){n/=p;e++;}if(e>0&&e<k)return false;if(e%k)A*=pow(p,k+e%k);}return n>1n?false:A;}
function sf(n){for(let p=2n;p*p<=n;p++)if(n%(p*p)===0n)return false;return true;}
function coeffs(x,k){
 const out=[];
 function go(A,R,i){if(i===k){out.push(A);return;}for(let b=1n;A*pow(b,k+i)<=x;b++)if(sf(b)&&gcd(b,R)===1n)go(A*pow(b,k+i),R*b,i+1);}
 go(1n,1n,1);return out.sort((a,b)=>a<b?-1:a>b?1:0);
}
function cf(A,B,Q,X,k,put){
 let pm2=0n,pm1=1n,qm2=1n,qm1=0n,j=0,steps=0;
 for(;;){
  let l=j===0?0n:1n,r=j===0?X+1n:(Q-qm2)/qm1+1n;
  if(r<=l)return steps;
  const test=t=>{
   const p=pm2+t*pm1,q=qm2+t*qm1, d=A*pow(p,k)-B*pow(q,k);
   if(!d)throw Error("irrational violated");
   return j%2===0?d<0n:d>0n;
  };
  if(!test(l))throw Error("invalid lower");
  if(test(r))return steps;
  while(r-l>1n){const m=(l+r)/2n;if(test(m))l=m;else r=m;}
  const p=pm2+l*pm1,q=qm2+l*qm1;if(q>Q)throw Error("above cap");
  put(p,q);steps++;
  [pm2,pm1]=[pm1,p];[qm2,qm1]=[qm1,q];j++;
 }
}
function get(X,k,h,forcedK=null){
 const K=forcedK??root(pow(X,k+1),2*k+1), C=coeffs(X,k), S=C.filter(a=>a<=K);
 const out=new Map(), cnt={coeffs:C.length,small:S.length,cfCalls:0,cfSteps:0,large:0,tests:0,smallHits:0,largeHits:0};
 function save(x,y,label){if(x>y)[x,y]=[y,x];if(x>0n&&y<=X&&y-x===h){out.set(x.toString(),label);cnt[label+"Hits"]++;}}
 function exactA(A,z){if(z>0n&&z%A===0n){const r=root(z/A,k);if(A*pow(r,k)===z)return r;}return 0n;}
 for(let i=0;i<S.length;i++)for(let j=i;j<S.length;j++){
  const A=S[i],B=S[j];if(h%gcd(A,B)!==0n)continue;
  if(A===B){for(let r=1n;r<=h;r++){const n=A*pow(r,k);if(exactA(A,n+h))save(n,n+h,"small");}continue;}
  for(let g=1n;pow(g,k)<=h;g++){
   const gk=pow(g,k);if(h%gk!==0n)continue;
   const d=h/gk,Q=root(X/B,k)/g;
   for(let f=1n;f<=Q&&pow(f,k-2)<=2n*h;f++){
    const n=B*pow(f,k);
    for(const z of [n-d,n+d])if(exactA(A,z))save(gk*z,gk*n,"small");
   }
   if(Q===0n)continue;
   cnt.cfCalls++;
   cnt.cfSteps+=cf(A,B,Q,X,k,(a,f)=>save(A*pow(g*a,k),B*pow(g*f,k),"small"));
  }
 }
 for(const A of C)if(A>K)for(let a=1n;A*pow(a,k)<=X;a++){
   const n=A*pow(a,k);cnt.large++;
   for(const y of [n-h,n+h])if(y>=1n&&y<=X){cnt.tests++;if(ftrial(y,k)!==false)save(n,y,"large");}
 }
 return {rows:[...out.keys()].sort(),cnt,K:K.toString()};
}
function literal(X,k,h){const out=[];for(let x=1n;x+h<=X;x++)if(ftrial(x,k)!==false&&ftrial(x+h,k)!==false)out.push(x.toString());return out.sort();}
function compare(X,k,h,K){
 const A=get(X,k,h,K),B=literal(X,k,h);
 if(A.rows.join()!==B.join())throw Error(JSON.stringify([X.toString(),k,h.toString(),A,B]));
 return {...A,X:X.toString(),k,h:h.toString()};
}
const runs=[
 compare(100000n,3,1n,null),compare(10000n,3,8n,10000n),compare(10000n,3,8n,1n),
 compare(30000n,3,120n,30000n),compare(30000n,3,120n,1n),
 compare(20000n,4,1n,null),compare(20000n,4,65n,20000n),compare(20000n,4,65n,1n),
 compare(20000n,5,211n,20000n),compare(120000n,4,1040n,120000n)
];

function intervalCF(){
 function rationalCF(a,b,Q){let qm1=0n,qm2=1n,pm1=1n,pm2=0n;const out=[];while(b){const t=a/b,p=pm2+t*pm1,q=qm2+t*qm1;if(q>Q)break;out.push(p+"/"+q);[a,b]=[b,a%b];[qm2,qm1]=[qm1,q];[pm2,pm1]=[pm1,p];}return out;}
 let checks=0,values=0,zeroTail=0;
 for(const k of [3,4,5]){const C=coeffs(1000000n,k);for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++){
  const A=C[i],B=C[j],M=2n**160n,m=root(B*pow(M,k)/A,k);
  for(const Q of [1n,2n,11n,127n]){
   const lo=rationalCF(m,M,Q),hi=rationalCF(m+1n,M,Q),out=[];
   if(lo.join()!==hi.join())throw Error("interval failed to certify CF prefix");
   cf(A,B,Q,1000000n,k,(p,q)=>out.push(p+"/"+q));
   if(lo.join()!==out.join())throw Error("CF prefix mismatch");
   checks++;values+=out.length;if(out.length===1)zeroTail++;
  }
 }}
 return {checks,values,zeroTail};
}
console.log(JSON.stringify({runs,intervalCF:intervalCF()}));
