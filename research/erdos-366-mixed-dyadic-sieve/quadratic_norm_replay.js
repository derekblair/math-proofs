"use strict";
// Exact forward branch 8*t^2+1: two charts in Z[sqrt(-2)].
const mul=([a,b],[c,d])=>[a*c-2n*b*d,a*d+b*c];
const norm=([a,b])=>a*a+2n*b*b;
const pow=(z,k)=>{let r=[1n,0n];for(let i=0;i<k;i++)r=mul(r,z);return r;};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
function root(n,e){
  let a=0n,b=1n<<BigInt(Math.ceil(n.toString(2).length/e));
  while(b-a>1n){const m=(a+b)/2n;if(m**BigInt(e)<=n)a=m;else b=m;}
  return a;
}
const floor=(a,b)=>a/b-(a<0n&&a%b!==0n?1n:0n);
const chart=(c,p,q)=>c===0?[q,p]:[p,q];
const small=[,,...[2,3,4,5].map(e=>[0,1].map(c=>Array.from({length:15},(_,j)=>{
  const q=BigInt(j+1);
  return Array.from({length:2*j+3},(_,i)=>{let p=BigInt(i)-q;return [p,q,pow(chart(c,p,q),e)];});
}).flat()))];
const grid=[,,...[2,3,4,5].map(e=>[0,1].map(c=>Array.from({length:33},(_,j)=>pow(chart(c,BigInt(j-16),8n),e))))];
function smallConvergent(z,D,L){
  let a=z,b=D,p0=0n,p1=1n,q0=1n,q1=0n;
  while(b){
    const h=floor(a,b),np=h*p1+p0,nq=h*q1+q0;
    if(nq>L)break;
    [a,b]=[b,a-h*b];[p0,p1]=[p1,np];[q0,q1]=[q1,nq];
  }
  if(q1===0n||q1>L|| (q1*z-p1*D)*L>D || (p1*D-q1*z)*L>D)
    throw Error("Dirichlet approximation");
  return [p1,q1];
}
function quadraticRoots(a,b,c){
  if(!a){
    if(!b){if(!c)throw Error("unexpected line component");return [];}
    return c%b===0n?[-c/b]:[];
  }
  const d=b*b-4n*a*c;
  if(d<0n)return [];
  const w=root(d,2),den=2n*a;
  if(w*w!==d)return [];
  return [...new Set([-b+w,-b-w].filter(x=>x%den===0n).map(x=>x/den))];
}
function recover(K,e,Q){
  const hit=new Set();
  const test=(c,p,q,w)=>{
    if(q<1n||q>Q||p< -q||p>q)return;
    const [r,s]=mul(K,w??pow(chart(c,p,q),e));
    if(r===1n||r===-1n)hit.add(chart(c,p,q).join(",")+","+r+","+s);
  };
  for(let c=0;c<2;c++){
    for(const [p,q,w] of small[e][c]){if(q>Q)break;test(c,p,q,w);}
    if(Q<16n)continue;
    let D=8n;while(D<32n*Q*Q)D*=2n;
    const evalAt=p=>mul(K,pow(chart(c,p,D),e))[0];
    const approximations=new Set();
    let fa=mul(K,grid[e][c][0])[0];
    for(let j=0;j<32;j++){
      let a=BigInt(j-16)*D/8n,b=a+D/8n;
      let fl=fa,fb=mul(K,grid[e][c][j+1])[0];fa=fb;
      if(!fl)approximations.add(a);
      if(!fb)approximations.add(b);
      if(!fl||!fb||(fl<0n)===(fb<0n))continue;
      while(b-a>1n){
        const m=(a+b)/2n,fm=evalAt(m);
        if(!fm){a=b=m;break;}
        if((fl<0n)===(fm<0n)){a=m;fl=fm;}else b=m;
      }
      approximations.add(a);
    }
    for(const z of approximations){
      if(e===2){
        for(let L=16n;L<=Q;L*=2n){
          const [a,b]=smallConvergent(z,D,L);
          for(let h=-10n;h<=10n;h++){
            const ev=q=>mul(K,pow(chart(c,a*q+h,b*q),2))[0];
            const v=ev(0n),w=ev(1n),u=ev(-1n);
            const A=(w+u)/2n-v,B=(w-u)/2n;
            for(const target of [1n,-1n])
              for(const q of quadraticRoots(A,B,v-target*b*b)){
                if(q<L||q>=2n*L||(a*q+h)%b)continue;
                test(c,(a*q+h)/b,q);
              }
          }
        }
        continue;
      }
      let a=z,b=D,p0=0n,p1=1n,q0=1n,q1=0n;
      while(b){
        const h=floor(a,b);[a,b]=[b,a-h*b];
        [p0,p1]=[p1,h*p1+p0];[q0,q1]=[q1,h*q1+q0];
        if(q1>Q)break;test(c,p1,q1);
      }
    }
  }
  return hit;
}
function* disk(N){
  for(let x=0n;x*x<=N;x++)
    for(let y=x===0n?1n:-root((N-x*x)/2n,2);x*x+2n*y*y<=N;y++)yield [x,y];
}
function solve(X){
  let leastT=null,calls=0,skipped=0;
  for(const e of [3,4,5]){
    const [i,j]=[3,4,5].filter(x=>x!==e);
    for(const a of disk(root(X,e+i))){
      const u=norm(a);
      const B=root(X/u**BigInt(i),e+j),D=root(X/u**BigInt(e+i),j);
      for(const b of disk(B<D?B:D)){
        const v=norm(b),K=mul(pow(a,i),pow(b,j)); 
        if(gcd(...K)!==1n){skipped++;continue;}
        calls++;
        const M=root(X/norm(K),e);
        for(const h of recover(K,e,root(M,2))){
          const [p,q,r,s]=h.split(",").map(BigInt),n=norm([p,q]);
          const y=r*s,t=y/2n;
          if(n<u||n<v||n>M||y<=0n||y%2n||8n*t*t+1n>X)continue;
          if(leastT===null||t<leastT)leastT=t;
        }
      }
    }
  }
  return {calls,skipped,leastT:leastT===null?null:String(leastT)};
}
function isCubefull(n){
  for(let p=2n;p*p<=n;p++)if(n%p===0n){
    let e=0;while(n%p===0n){n/=p;e++;}if(e<3)return false;
  }
  return n===1n;
}
function egcd(a,b){
  if(!b)return [a,1n,0n];
  const [g,u,v]=egcd(b,a%b);
  return [g,v,u-(a/b)*v];
}
let positives=0,literal=0,quadraticPositives=0;
for(const e of [2,3,4,5])for(let q=16n;q<=33n;q++)for(let c=0;c<2;c++){
  const z=chart(c,1n,q),[a,b]=pow(z,e),[g,u,v]=egcd(a,-2n*b);
  if(g!==1n&&g!==-1n)continue;
  const K=[g*u,g*v],expect=new Set();
  const rec=recover(K,e,33n);
  for(let d=1n;d<=33n;d++)for(let n=-d;n<=d;n++)for(let j=0;j<2;j++){
    const w=chart(j,n,d),[r,s]=mul(K,pow(w,e));literal++;
    if(r===1n||r===-1n)expect.add(w.join(",")+","+r+","+s);
  }
  if(rec.size!==expect.size||![...expect].every(h=>rec.has(h)))throw Error("fixed row");
  if(!rec.has(z.join(",")+",1,"+mul(K,pow(z,e))[1]))throw Error("missing planted point");
  positives++;
  if(e===2)quadraticPositives++;
}
for(const X of [2n,100n,10000n,1000000n,100000000n]){
  const t=solve(X);
  let brute=null;for(let j=1n;8n*j*j+1n<=X;j++)if(isCubefull(8n*j*j+1n)){brute=String(j);break;}
  if(t.leastT!==brute)throw Error("complete small mismatch");
  console.log(JSON.stringify({X:String(X),...t}));
}
console.log(JSON.stringify({positives,literal,quadraticPositives}));
for(const s of process.argv.slice(2)){
  if(!/^[1-9][0-9]*$/.test(s))throw Error("positive integer cutoff required");
  console.log(JSON.stringify({X:s,...solve(BigInt(s))}));
}
