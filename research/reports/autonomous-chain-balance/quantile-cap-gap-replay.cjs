let seed=9817;function rnd(m){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m}
function moments(n,pred,A,B){
 let all=(1<<n)-1,N=n+1,maps=Array.from({length:1<<n},()=>new Map());maps[0].set(0,1n);
 function pop(v){let c=0;for(;v;v&=v-1)c++;return c}
 for(let m=0;m<all;m++){let r=pop(m)+1;for(let [key,w] of maps[m]){let a=key%(N+1),b=Math.floor(key/(N+1));
 for(let v=0;v<n;v++)if(!(m>>v&1)&&(pred[v]&m)===pred[v]){
 let aa=a||((A>>v&1)?r:0),bb=b||((B>>v&1)?r:0),j=aa+(N+1)*bb,mm=m|1<<v;
 maps[mm].set(j,(maps[mm].get(j)||0n)+w)}}}
 let W=0n,F=0n,G=0n,C=0n,C2=0n,A2=0n,B2=0n,CD=0n,CE=0n,D2=0n,E2=0n;
 for(let [key,w] of maps[all]){let a=key%(N+1)||N,b=Math.floor(key/(N+1))||N,c=Math.min(a,b),d=a-c,e=b-c;
 W+=w;F+=w*BigInt(b);G+=w*BigInt(a);C+=w*BigInt(c);C2+=w*BigInt(c*(c+1));A2+=w*BigInt(a*(a+1));B2+=w*BigInt(b*(b+1));CD+=w*BigInt(c*d);CE+=w*BigInt(c*e);D2+=w*BigInt(d*(d+1));E2+=w*BigInt(e*(e+1));}
 return {N:BigInt(N),W,F,G,C,C2,A2,B2,CD,CE,D2,E2}
}

function gcd(a,b){if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a}
function fr(a,b=1n){let g=gcd(a,b);return [a/g,b/g]}
function add(a,b){return fr(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function mul(a,b){return fr(a[0]*b[0],a[1]*b[1])}
function pow(a,k){return fr(a[0]**BigInt(k),a[1]**BigInt(k))}
function lnPartialUpper(a,b,m=8){let x=fr(a-b,a+b),x2=mul(x,x),s=fr(0n);
 for(let j=0;j<m;j++)s=add(s,mul(pow(x,2*j+1),fr(2n,BigInt(2*j+1))));
 return add(s,mul(pow(x,2*m+1),fr(2n*x2[1],BigInt(2*m+1)*(x2[1]-x2[0]))))}
const ln2=lnPartialUpper(2n,1n);
function lnUpper(a,b){let k=0n;while(a>=2n*b){b*=2n;k++}return add(lnPartialUpper(a,b),mul(fr(k),ln2))}
function entropyLower(C,F,m=8){let e=fr(F-C,F),v=fr(0n);for(let j=2;j<=m;j++)v=add(v,mul(pow(e,j),fr(1n,BigInt(j*(j-1)))));return v}
let checks=0,logCertified=0,momentCertified=0,newCrit=0,nearNew=0,sharper=0,first=null;
for(let z=0;z<15000;z++){let n=3+rnd(8),pred=Array(n).fill(0);
 for(let v=0;v<n;v++)for(let u=0;u<v;u++)if(rnd(10)<3)pred[v]|=1<<u;
 let A=rnd(1<<n),B=rnd(1<<n);
 for(let [a,b] of [[A,B],[B,A]]){let m=moments(n,pred,a,b),{N,W,F,G,C,C2,A2,B2,CD,CE,D2}=m,D=G-C,Q=N+1n,S=N*W,V=S*B2-Q*F*F,T=D*S*A2-Q*G*D*D,L=S*CD-Q*F*D;
  if(V<0n||T<0n||G*D2>D*A2)throw Error('moment bound');if(L>0n&&G*L*L>V*T)throw Error('Cauchy');
  let entropy=entropyLower(C,F);if(S*CE*entropy[1]<Q*F*C*entropy[0])throw Error("entropy U");
  let crit=Q*F*C+3n*S*CE-2n*Q*F*D,good0=crit>0n&&G*crit*crit>4n*V*T,good1;
  if(D===0n)good1=crit>0n;
  else {let log=add(fr(1n),lnUpper(G,D));let sq=D*D*Q*V*log[0]*log[0],den=log[1]*log[1];
    if(L>0n&&L*L*den>sq)throw Error("IFR covariance");
    good1=crit>0n&&crit*crit*den>4n*sq;
  }
  let bal=2n*CD<C2+4n*CE,near=200n*G<=207n*F,old=36n*G<=37n*F,clone=S*B2>Q*F*G;
  if((good0||good1||near)&&!bal)throw Error("criterion fail");
  checks++;if(good0)momentCertified++;if(good1)logCertified++;if(good1&&!good0){sharper++;if(!first)first={n,pred,A:a,B:b,m:Object.fromEntries(Object.entries(m).map(([k,v])=>[k,String(v)]))}}
  if(good1&&!clone&&!old)newCrit++;if(near&&!old)nearNew++;
 }
}
console.log({checks,logCertified,momentCertified,sharper,newCrit,nearNew,first});

function require(x,msg){if(!x)throw Error(msg)}
let m1=moments(7,[0,1,0,4,0,8,4],81,58);
require(m1.N*m1.W*m1.CD>(m1.N+1n)*m1.C*(m1.G-m1.C),"plain c covariance fixture");
let m2=moments(7,[0,0,1,4,2,0,18],45,68);
require(m2.CD*m2.C>m2.C2*(m2.G-m2.C),"normalized c covariance fixture");
let m3=moments(10,[0,1,2,0,1,21,17,8,68,194],940,730),v=m3.N*m3.W*m3.B2-(m3.N+1n)*m3.F*m3.F;
require(m3.N*m3.W*m3.CD>(m3.N+1n)*m3.F*(m3.G-m3.C),"reference covariance fixture");
require(v<=(m3.N+1n)*m3.F*(m3.G-m3.F),"necessary skew variance fixture");
console.log("all three naive covariance counterexamples replayed");
