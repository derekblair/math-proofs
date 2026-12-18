'use strict';
const pc=x=>{let c=0;while(x){c++;x&=x-1}return c};
const bin=(n,k)=>{let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b};
const seq=n=>Array.from({length:n},(_,i)=>i);
let cases=0, comparisons=0, orientations=0, hardColumns=0;
for(const n of [7,9,11]) {
 const U=(1<<n)-1;
 // Enumerate sign templates modulo global negation.
 for(let S=1;S<=U;S++){
   const k=pc(S);if(k<3||k>5)continue;
   const X=U^S,m=n-k,expected=Number(seq(m+1).reduce((p,h)=>p+(Math.abs(m-2*h)<k?bin(m,h):0n),0n))*2**(k-1);
   for(let T=X;;T=(T-1)&X){
     let count=0;const sig=new Map();
     for(let w=0;w<1<<(n-1);w++){
       const v=m-2*pc((w^T)&X), actual=Math.abs(v)<k;
       // For all projected sign patterns check the exact nonconstant criterion
       // and identify the monotonicity direction of each coordinate by influence.
       if(n<=9){
         let least=1,most=0,plus=0,minus=0;
         for(let L=S;;L=(L-1)&S){
           const val=Number(v+k-2*pc((w^L)&S)>0);least=Math.min(least,val);most=Math.max(most,val);
           if(val)for(let z=S;z;z&=z-1){const b=z&-z;if(v+k-2*pc((w^(L^b))&S)<=0){if(L&b)minus|=b;else plus|=b;}}
           if(!L)break;
         }
         if((least!==most)!==actual||(actual&&(plus!==(S&~w)||minus!==(w&S))))throw Error('essential variables');
         orientations++;
       }
       if(actual){count++;const w0=w&S,b=S&-S,q=w0&b?w0^S:w0;sig.set(q,1+(sig.get(q)||0));}
     }
     if(count!==expected)throw Error('exact survival count');
     if(sig.size!==(1<<(k-1)))throw Error('antipodal live coverage');
     hardColumns++;if(!T)break;
   }
 }
}
function dist(k,d,s,t){ // d coordinates use opposite signs.
 const n=k-d;let disagree=0n, agree=0n,f=0n,g=0n;
 const A=seq(n+1).map((_,i)=>bin(n,i)),B=seq(d+1).map((_,i)=>bin(d,i));
 for(let a=0;a<=n;a++)for(let b=0;b<=d;b++){
   const v=(n-2*a)+(d-2*b)+s>0,w=(n-2*a)-(d-2*b)+t>0,c=A[a]*B[b];
   if(v!==w)disagree+=c;else agree+=c;
   if(v)f+=c;if(w)g+=c;
 }
 return {disagree,agree,f,g};
}
let seed=42215,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
for(let i=0;i<1480;i++){
 const k=23+rand(125),D=Math.ceil(k/4),d=D+rand(k-2*D+1),s0=Math.floor(Math.sqrt(k)/4),allowed=seq(2*s0+1).map(j=>j-s0).filter(x=>(x+k)%2!==0);
 if(!allowed.length)continue;
 const s=allowed[rand(allowed.length)],t=allowed[rand(allowed.length)],N=1n<<BigInt(k),a=dist(k,d,s,t);
 for(const x of [a.disagree,a.agree,a.f,N-a.f,a.g,N-a.g])if(x*100n<N)throw Error('finite robustness');
 if(k<=28&&i%15===0){
   // Check the independent-walk formula by direct assignment enumeration
   // on a small truncation using the same relative sign geometry.
   const j=11,e=3+(i%6),b=dist(j,e,0,0);let diff=0n;
   for(let w=0;w<1<<j;w++)if((j-2*pc(w)>0)!==(j-2*pc(w^((1<<e)-1))>0))diff++;
   if(diff!==b.disagree)throw Error('literal independent walk');comparisons++;
 }
 cases++;
}
console.log({hardColumns,orientationChecks:orientations,robustPairs:cases,literalComparisonChecks:comparisons});


let walsh=0, characterSet=0;
for(const k of [3,5,7,9,11]){
 const H=1<<k,F=seq(H).map(w=>k-2*pc(w)>0?1:-1);
 for(let d=1;d<H;d<<=1)for(let i=0;i<H;i+=2*d)for(let j=0;j<d;j++){
   const a=F[i+j],b=F[i+d+j];F[i+j]=a+b;F[i+d+j]=a-b;
 }
 let seen=new Set();
 for(let i=0;i<H;i++){const m=pc(i),l=(k-1)/2;
  if(m%2===0){if(F[i])throw Error('even spectrum');}
  else {const v=(m-1)/2;if(BigInt(F[i])*bin(2*l,2*v)!==2n*bin(2*l,l)*bin(l,v)*(v%2?-1n:1n))throw Error('odd spectrum');
    seen.add(i&((1<<(k-1))-1));}
  walsh++;
 }
 if(seen.size!==H/2)throw Error('odd restriction is not character basis');
 characterSet+=seen.size;
}
console.log({walsh,characterSet});