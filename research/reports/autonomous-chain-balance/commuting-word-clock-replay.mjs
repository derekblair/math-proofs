import assert from 'node:assert/strict';
const iv=x=>[BigInt(x),0n,1n];
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function norm(a,b,d){if(d<0n){a=-a;b=-b;d=-d;}const g=gcd(gcd(a,b),d);assert(g);return [a/g,b/g,d/g];}
const neg=([a,b,d])=>[-a,-b,d],add=([a,b,d],[c,e,f])=>norm(a*f+c*d,b*f+e*d,d*f);
const sub=(a,b)=>add(a,neg(b)),mul=([a,b,d],[c,e,f])=>norm(a*c+5n*b*e,a*e+b*c,d*f);
function sign([a,b]){if(a===0n)return b<0n?-1:b===0n?0:1;if(b===0n||(a<0n)===(b<0n))return a<0n?-1:1;
 const d=a*a-5n*b*b;return (d>0n?1:d<0n?-1:0)*(a<0n?-1:1);}
const mag=x=>sign(x)<0?neg(x):x,cmp=(a,b)=>sign(sub(a,b));
const alpha=[-1n,1n,2n],beta=[-1n,-1n,2n],hs=[-3n,1n,2n]; // alpha / beta
const a2=mul(alpha,alpha);
const T=[[[1n,2n],[2n,3n]],[[20n,34n],[34n,54n]]];
const Q=[[-9n,4n,1n],[-1407n,629n,38n]];
const tm=(a,[x,y])=>a.map(([p,q])=>p*x+q*y);
function spectrum(w,Q1,T1){
 const n=w.length, A=[iv(1)],B=Array(n+1),L=[[0n,1n]],R=Array(n+1);
 B[n]=iv(1);R[n]=[0n,1n];
 for(let j=0;j<n;j++){A.push(mul(A.at(-1),Q1[w[j]]));if(T1)L.push(tm(T1[w[j]],L.at(-1)));}
 for(let j=n-1;j>=0;j--){B[j]=mul(Q1[w[j]],B[j+1]);if(T1)R[j]=tm(T1[w[j]],R[j+1]);}
 let z=0;
 while(z<n&&cmp(mag(A[z+1]),mag(B[z+1]))>=0)z++;
 assert(cmp(mag(A[z]),mag(B[z]))>=0);
 if(z<n)assert(cmp(mag(A[z+1]),mag(B[z+1]))<0);
 return {A,B,L,R,z};
}
let words=0,genuine=0,near=0,far=0,nonzero=0,zero=0,mixedTies=0,dominant=0,centerMoves=0;
function collect(w){
 const n=w.length;
 const {A,B,L,R,z}=spectrum(w,Q,T);
 words++;
 for(let j=0;j<=n;j++){
   const u=mul(hs,A[j]),v=mul(hs,B[j]);
   const [a,b]=L[j],[c,d]=R[j];
   const orig=sign(sub(iv(a*c),mul(a2,iv(b*d))));
   const calc=sign(add(mul(add(a2,iv(1)),add(u,v)),mul(sub(mul(beta,beta),a2),mul(u,v))));
   assert.equal(orig,calc);genuine++;
   if(j<z-4||j>z+4){far++;assert.equal(orig,j<z?sign(u):sign(v));}else near++;
   if(n<18||j<6||j+6>n)continue;
   for(const [bb,cc,dd] of [[1,1,-1],[1,-1,5],[3,2,0],[0,-4,6],[-1,0,0],[0,0,2],[2,-3,-4],[-3,1,6]]){
     const a1=mul(iv(bb),A[j]), b1=mul(iv(cc),B[j]);
     const lead=add(a1,b1), rest=mul(iv(dd),mul(A[j],B[j]));
     const expected=sign(lead)||sign(rest);
     const observed=sign(add(lead,rest));
     assert.equal(expected,observed);
     if(sign(lead))nonzero++;else{zero++;if(sign(rest))mixedTies++;}
     if((j<z-4||j>z+4)&&bb&&cc){assert.equal(observed,j<z?sign(a1):sign(b1));dominant++;}
   }
 }
 const k=Math.max(0,z-3),j=Math.min(n,z+4);
 const cut=[w.slice(0,k),w.slice(k,j),w.slice(j)];
 const middle=spectrum(cut[1],Q,null);
 for(let i=k;i<=j;i++){
    assert.equal(cmp(A[i],mul(A[k],middle.A[i-k])),0);
    assert.equal(cmp(B[i],mul(B[j],middle.B[i-k])),0);
    centerMoves++;
 }
}
for(let n=1;n<=9;n++)for(let bits=0;bits<1<<n;bits++)collect(Array.from({length:n},(_,i)=>bits>>i&1));
let st=971;function rand(){st=(Math.imul(st,1664525)+1013904223)>>>0;return st>>>25;}
for(let f=0;f<250;f++){
 const n=18+rand()%45;const p=Array.from({length:n},()=>rand()&1);
 collect(p);
 if(f%3===0)collect(p.concat(p.slice().reverse()));
}
let density=0;
for(const [p,q] of [[2n,3n],[2n,5n],[3n,7n]]){
 let X=1n,Y=1n,a=0,b=0;
 while(a<1200&&b<1200){if(a>=20&&b>=20&&6n*X>7n*Y&&5n*X<6n*Y)density++;
  if(X<Y) {X*=p;a++;}else{Y*=q;b++;}}
}
assert(density>5);
console.log({words,genuine,near,far,nonzero,zero,mixedTies,dominant,centerMoves,density});
const blocks=[{p:[0,1,0],a:0,b:1},{p:[0,1,3,7,47,0,32,97],a:0,b:4}];
let literalWords=0,literalCuts=0;
function literal(w){
 let mark=-1;const p=[],events=[];
 for(const id of w){const {p:loc,a,b}=blocks[id],o=p.length;
   for(let j=0;j<loc.length;j++){
      let c=((1n<<BigInt(o))-1n)|(BigInt(loc[j])<<BigInt(o));
      if(j===a&&mark>=0){c^=1n<<BigInt(mark);events.push([mark,o+a]);}p.push(c);
   }
   mark=o+b;
 }
 for(let j=0;j<p.length;j++)for(let i=0;i<j;i++)if(p[j]>>BigInt(i)&1n)assert.equal(p[i]&p[j],p[i]);
 let q=new Map([[0n,[1n,...events.map(()=>0n)]]]);
 for(let t=0;t<p.length;t++){const nq=new Map();
   for(const [m,c] of q)for(let i=0;i<p.length;i++){
      const bit=1n<<BigInt(i);if((m&bit)||(p[i]&m)!==p[i])continue;
      const z=m|bit,prior=nq.get(z)??Array(events.length+1).fill(0n);prior[0]+=c[0];
      events.forEach(([u,v],j)=>{prior[j+1]+=i===u&&(m>>BigInt(v)&1n)?c[0]:c[j+1];});
      nq.set(z,prior);
   }
   q=nq;
 }
 const [total,...event]=q.get((1n<<BigInt(p.length))-1n),{L,R}=spectrum(w,Q,T);
 for(let j=1;j<w.length;j++){const [a,b]=L[j],[c,d]=R[j];assert.equal(total,b*d+a*c);assert.equal(event[j-1],a*c);literalCuts++;}
 literalWords++;
}
for(let n=2;n<=6;n++)for(let trial=0;trial<8;trial++)literal(Array.from({length:n},()=>rand()&1));
console.log({literalWords,literalCuts});

const resetT=[[[3n,1n],[1n,3n]],[[1n,3n],[3n,1n]],[[2n,2n],[2n,2n]]];
const resetQ=[[1n,0n,2n],[-1n,0n,2n],iv(0)];
let resets=0,doubleAbsent=0,singleTwoSided=0,oneAbsent=0;
for(let n=1;n<=7;n++)for(let i=0;i<3**n;i++){
 let k=i;const w=Array.from({length:n},()=>{const a=k%3;k=Math.floor(k/3);return a;});
 const totalResets=w.filter(x=>x===2).length;if(!totalResets)continue;
 let l=iv(1);const R=Array(n+1);R[n]=iv(1);
 for(let j=n-1;j>=0;j--)R[j]=mul(resetQ[w[j]],R[j+1]);
 for(let j=0;j<n;j++){
   const r=R[j+1], observed=(!sign(l)?1:0)+(!sign(r)?1:0);
   assert.equal(observed,(w.slice(0,j).includes(2)?1:0)+(w.slice(j+1).includes(2)?1:0));
   if(!observed){assert(totalResets===1&&w[j]===2);singleTwoSided++;}
   else if(observed===2)doubleAbsent++;else oneAbsent++;
   l=mul(l,resetQ[w[j]]);
 }
 let a=[2n,0n];for(const c of w)a=tm(resetT[c],a);
 assert.equal(a[0]-a[1],0n);assert.equal(sign(l),0);resets++;
}
console.log({resets,doubleAbsent,singleTwoSided,oneAbsent});
