const S=10n**18n,N=16384, Plo=3141592653589793238n, Phi=3141592653589793239n; // verified by Machin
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
 return v[0];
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
}
certifyPi();
const T=rat(893n,500n),T2=mul(T,T); let tot=0n;
for(let j=0;j<N;j++){
 const y=Plo*BigInt(j)/(4n*BigInt(N)),sin=sineAt(y);
 const q=sin*sin/S;
 let d=ln2[1];
 if(q>0n){let [l]=negln(q),[m]=negln(S-q); d-=(q*l+(S-q)*m)/S;}
 tot+=expNegLower(mul(T2,[d,d])[1]);
}
const integrated=tot/BigInt(N);
// B = sqrt(pi/2) T times average over [0,pi/4], lower sqrt(pi/2)>1.25331413.
const B=mul(mul([integrated,integrated],T),rat(125331413n,100000000n))[0];
if(B<=108543n*S/100000n)throw Error('lower insufficient '+B);
console.log(String(B),Number(B)/Number(S));
