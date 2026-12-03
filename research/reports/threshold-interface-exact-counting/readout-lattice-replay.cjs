
const eq=(q)=>{if(!q)throw Error("exact check failed")};
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const ceil=(a,b)=>Math.floor((a+b-1)/b);
const u=(k,d,p,r)=>Math.max(0,ceil(ceil(k,d),p-1)-r);
function vec(p,k){let a=[1n,...Array(p-1).fill(0n)];for(let i=0;i<k;i++)a=a.map((v,j)=>a[(j+p-1)%p]-v);return a}
function fact(p,r,t){
  if(t<=r*(p-1)){const a=[];while(t){const x=Math.min(p-1,t);a.push(x);t-=x;}return a;}
  return [t-(r-1)*(p-1),...Array(r-1).fill(p-1)];
}
let ring=0,sharp=0,random=0,mixed=0,relations=0;const table=[];
for(const p of [2,3,5,7,11,13,17,19])for(let t=1;t<=90;t++){
  const z=vec(p,t);eq(z.reduce(gcd,0n)===BigInt(p)**BigInt(Math.floor((t-1)/(p-1))));ring++;
  for(let r=1;r<=5;r++){
    const x=fact(p,r,t);eq(x.length<=r&&x.reduce((a,b)=>a+b,0)===t);
    const y=x.map(k=>vec(p,k).reduce(gcd,0n)).reduce((a,b)=>a*b,1n);
    eq(y===BigInt(p)**BigInt(u(t,1,p,r)));sharp++;
  }
}
let seed=373371;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
function pop(x){let s=0;for(;x;x&=x-1)s++;return s;}
for(let trial=0;trial<510;trial++){
  const n=2+rnd(9),d=1+rnd(Math.min(4,n)),p=[2,3,5][rnd(3)],r=1+rnd(3),N=1<<n;
  const pol=Array.from({length:r},()=>Array.from({length:2*n+6},()=>{let s=0;do s=rnd(N);while(pop(s)>d);return [s,rnd(p)]}));
  const phi=Array.from({length:p**r},()=>BigInt(rnd(29)-14)),a=Array(N).fill(0n);
  for(let x=0;x<N;x++){let pos=0;for(const q of pol){let y=0;for(const [s,w]of q)if((s&x)===s)y+=w;pos=p*pos+y%p}a[x]=phi[pos]}
  for(let b=1;b<N;b*=2)for(let x=0;x<N;x++)if(x&b)a[x]-=a[x^b];
  for(let x=0;x<N;x++){eq(a[x]%(BigInt(p)**BigInt(u(pop(x),d,p,r)))===0n);random++}
}
for(const [p,r,d,k] of [[2,1,3,12],[2,3,2,14],[3,2,2,18],[5,1,2,20],[3,1,1,7],[2,1,1,7]]){
 const t=ceil(k,d),ex=fact(p,r,t),N=1<<t;
 const selectors=[];for(let j=0;j<ex.length;j++){const z=vec(p,ex[j]);selectors.push(z.findIndex(v=>v!==0n&&v%(BigInt(p)**BigInt(Math.floor((ex[j]-1)/(p-1)+1)))!==0n));}
 let g=0n;const coeff=Array(p**ex.length).fill(0n);
 const digit=(v)=>{let z=0,o=0;for(const h of ex){let w=0;for(let j=0;j<h;j++)w+=(v>>(o+j))&1;o+=h;z=p*z+w%p;}return z;}
 for(let U=0;U<N;U++)coeff[digit(U)]+=((t-pop(U))%2)?-1n:1n;
 g=coeff.reduce(gcd,0n);eq(g===BigInt(p)**BigInt(u(k,d,p,r)));
 for(let x=0;x<N;x++){
  const b=Array(coeff.length).fill(0n);
  for(let U=0;U<N;U++)b[digit(U&x)]+=((t-pop(U))%2)?-1n:1n;
  eq(b.every((v,j)=>v===(x===N-1?coeff[j]:0n)));relations++;
 }
}
for(let k=1;k<=84;k++)for(let d=1;d<=9;d++){eq(gcd(2n**BigInt(u(k,d,2,2)),3n**BigInt(u(k,d,3,1)))===1n);mixed++}

let qpow=0,weights=0,weightedCoeffs=0,compiler=0;
const posceil=(x,y)=>x<=0?0:ceil(x,y);
function spec(p,a,d){const q=p**a;return {q,d,L:q-1,B:q-q/p};}
function schedule(p,K,k){
 const D0=K.reduce((z,x)=>z+x.d*x.L,0),D1=Math.max(...K.map(x=>x.d*x.B));
 const e=posceil(k-D0,D1),h=K.findIndex(x=>x.d*x.B===D1),u=K.map(x=>x.L);
 u[h]+=e*K[h].B;let rem=k;
 const t=K.map((z,i)=>{const s=Math.min(rem,z.d*u[i]);rem-=s;return ceil(s,z.d);});
 eq(rem===0);
 const g=t.reduce((z,a,i)=>z*vec(K[i].q,a).reduce(gcd,0n),1n);
 eq(g===BigInt(p)**BigInt(e));
}
for(const p of [2,3,5,7])for(let a=1;a<=4&&p**a<=140;a++){
 const {q,L,B}=spec(p,a,1);let v=[1n,...Array(q-1).fill(0n)];for(let j=0;j<=150;j++){
  eq(v.reduce(gcd,0n)===BigInt(p)**BigInt(posceil(j-L,B)));qpow++;
  v=v.map((x,i)=>v[(i+q-1)%q]-x);
 }
}
for(let z=0;z<380;z++){
 const p=[2,3,5][rnd(3)],K=Array.from({length:1+rnd(4)},()=>spec(p,1+rnd(p===5?2:3),1+rnd(6)));
 for(let k=1;k<=50;k++){schedule(p,K,k);weights++;}
}
for(let trial=0;trial<340;trial++){
 const n=3+rnd(7),p=[2,3,5][rnd(3)],K=Array.from({length:1+rnd(3)},()=>spec(p,1+rnd(2),1+rnd(Math.min(5,n))));
 const N=1<<n,G=K.reduce((s,x)=>s*x.q,1),D0=K.reduce((z,x)=>z+x.d*x.L,0),D1=Math.max(...K.map(x=>x.d*x.B));
 const pol=K.map(({d,q})=>Array.from({length:2*n+6},()=>{let a=0;do a=rnd(N);while(pop(a)>d);return [a,rnd(q)];}));
 const phi=Array.from({length:G},()=>BigInt(rnd(39)-19)),A=Array(N).fill(0n);
 for(let x=0;x<N;x++){let where=0;for(const [i,g] of K.entries()){let w=0;for(const [s,a] of pol[i])if((s&x)===s)w+=a;where=where*g.q+w%g.q;}A[x]=phi[where];}
 for(let b=1;b<N;b*=2)for(let x=0;x<N;x++)if(x&b)A[x]-=A[x^b];
 for(let x=0;x<N;x++){eq(A[x]%(BigInt(p)**BigInt(posceil(pop(x)-D0,D1)))===0n);weightedCoeffs++;}
 // Truncated group-ring factor-depth DP modulo p^h, on realized Boolean inputs.
 if(trial<80){
  const h=1+rnd(3),mod=BigInt(p)**BigInt(h),norm=v=>(v%mod+mod)%mod;
  const T=K.reduce((s,z)=>s+z.L,0)+(h-1)*Math.max(...K.map(z=>z.B));
  let stride=G;
  const terms=[];for(const [i,g] of K.entries()){stride/=g.q;for(const [s,a] of pol[i])if(a)terms.push({s,a,q:g.q,stride});}
  for(let Z=0;Z<8;Z++){
    const x=rnd(N),q=Array.from({length:T+1},()=>new Map());q[0].set(0,1n);let seen=0;
    for(const {s,a,q:m,stride:j} of terms)if((s&x)===s){
      seen++;for(let f=Math.min(seen,T);f>0;f--)for(const [key,v] of q[f-1]){
        const c=Math.floor(key/j)%m,key2=key+j*((c+a)%m-c),w=q[f];
        w.set(key,(w.get(key)??0n)-v);w.set(key2,(w.get(key2)??0n)+v);
      }
    }
    let predicted=0n,expected=0n;
    for(const w of q)for(const [index,v] of w)predicted+=v*phi[index];
    for(let s=x;;s=(s-1)&x){expected+=A[s];if(!s)break;}
    eq(norm(predicted)===norm(expected));compiler++;
  }
 }
}

console.log(JSON.stringify({ring,sharp,random,mixed,relations,qpow,weights,weightedCoeffs,compiler}));
