const S=10n**18n,N=2048, Plo=3141592653589793238n, Phi=3141592653589793239n; // verified by Machin
const ceil=(a,b)=>(a+b-1n)/b;
const rat=(a,b)=>[a*S/b,ceil(a*S,b)];
const add=([a,b],[c,d])=>[a+c,b+d];
const sub=([a,b],[c,d])=>[a-d,b-c];
const mul=([a,b],[c,d])=>[a*c/S,ceil(b*d,S)];
const div=([a,b],c)=>[a/c,ceil(b,c)];
const inv=([a,b])=>[S*S/b,ceil(S*S,a)];
function log1to2(x) {
 const z=rat(x-S,x+S),z2=mul(z,z);let p=z,v=[0n,0n];
 for(let j=0;j<22;j++){v=add(v,div(p,BigInt(2*j+1)));p=mul(p,z2);}
 return [2n*v[0],2n*v[1]+1n];
}
const ln2=log1to2(2n*S);
function negln(x) {
 let a=x,k=0n;while(a<S){a*=2n;++k;}
 const z=log1to2(a);return [k*ln2[0]-z[1],k*ln2[1]-z[0]];
}
function sineAt(x) {
 const X=[x,x],xs=mul(X,X); let p=X,v=X;
 for(let j=1;j<=11;j++){
   p=div(mul(p,xs),BigInt((2*j)*(2*j+1)));
   v=j%2?sub(v,p):add(v,p);
 }
 // ending on negative term: lower is valid.
 return [v[0],v[1]+1n];
}
function expNegLower(x) {
 if(x<0n||x>3n*S)throw [x];
 let p=[S,S],v=p;
 for(let j=1;j<=36;j++){p=div(mul(p,[x,x]),BigInt(j));v=add(v,p);}
 return inv([v[0],v[1]+1n])[0];
}
function certifyPi(){
 const Z=10n**26n;
 function arctan(m){
  let l=0n,h=0n;
  for(let j=0;j<32;j++){
   const d=BigInt(2*j+1)*m**BigInt(2*j+1),x=Z/d,y=ceil(Z,d);
   if(j%2){l-=y;h-=x;}else{l+=x;h+=y;}
  }
  return [l,h+1n]; // next positive term is below one Z-unit
 }
 const [a,b]=arctan(5n),[c,d]=arctan(239n);
 if(16n*a-4n*d < Plo*(Z/S)||16n*b-4n*c > Phi*(Z/S))throw Error("pi interval");
 if(2n*125331413n**2n*S >= Plo*100000000n**2n)throw Error("sqrt(pi/2) interval");
 if(2n*125331414n**2n*S <= Phi*100000000n**2n)throw Error("sqrt(pi/2) upper interval");
}
certifyPi();
const Q=[];
for(let j=0;j<=N;j++){
 const d=2n*BigInt(N),x=Plo*BigInt(j)/d,y=ceil(Phi*BigInt(j),d);
 const [sl]=sineAt(x),[,sh]=sineAt(y);
 const low=sl*sl/S, high=(j===N?S:ceil(sh*sh,S));
 Q.push([low,high>S?S:high]);
}
function ent(q){
 if(q===0n||q===S)return [0n,0n];
 const [a,b]=negln(q),[c,d]=negln(S-q);
 return [(q*a+(S-q)*c)/S,ceil(q*b+(S-q)*d,S)];
}
const Ql=Q.map(q=>[q[0],ent(q[0])[1]]), Qh=Q.map(q=>[q[1],ent(q[1])[1]]);
const step=S/2048n;
const ep=S-step+ceil(step*step,2n*S); // e^-step <= 1-step+step²/2
const ex=[S];
for(let j=1;j<=40960;j++)ex.push(ceil(ex[j-1]*ep,S));
const cache=new Map();
function pBounds(p){
 const id=String(p);
 if(!cache.has(id)) cache.set(id,[negln(p)[0],negln(S-p)[0]]);
 return cache.get(id);
}
function bound(t0,t1,p0,p1){
 const [al,bl]=pBounds(p0),[ah,bh]=pBounds(p1),t2=t0*t0/S;
 let tot=0n;
 for(let j=0;j<N;j++){
  let d=0n;
  if(Q[j+1][1]<p0){const [q,h]=Qh[j+1];d=(q*al+(S-q)*bl)/S-h;}
  else if(Q[j][0]>p1){const [q,h]=Ql[j];d=(q*ah+(S-q)*bh)/S-h;}
  if(d<=0n){tot+=S;continue;}
  let ix=t2*d/(S*step); if(ix>40960n)ix=40960n;
  tot+=ex[Number(ix)];
 }
 return ceil(ceil(tot,BigInt(N))*t1*125331414n,S*100000000n);
}
const a=(l,h)=>BigInt(l)*S/BigInt(h);
const target=a(108543,100000);
const stack=[
 [a(8,10),a(16,10),a(5,1000),a(1,2),0],
 [a(19,10),a(8,1),a(5,1000),a(1,2),0],
 [a(16,10),a(19,10),a(5,1000),a(4,10),0]
];
let ct=0, top=0n, maxD=0;
while(stack.length){
 const [t0,t1,p0,p1,depth]=stack.pop();let u=bound(t0,t1,p0,p1);ct++;maxD=Math.max(maxD,depth);
 if(u<target){if(u>top)top=u;continue;}
 if(depth>=35){throw Error(['FAILED',t0,t1,p0,p1,u,ct,maxD].join(' '));}
 if((t1-t0)*S>(p1-p0)*10n*t1){
  const m=(t1+t0)/2n;stack.push([t0,m,p0,p1,depth+1],[m,t1,p0,p1,depth+1]);
 }else{
  const m=(p1+p0)/2n;stack.push([t0,t1,p0,m,depth+1],[t0,t1,m,p1,depth+1]);
 }
 if(ct%10000===0)console.log('progress',ct,stack.length,maxD);
}
console.log('done',ct,stack.length,maxD,String(top));
