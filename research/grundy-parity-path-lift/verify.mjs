import assert from 'node:assert/strict';
const pop=n=>n.toString(2).replaceAll("0","").length;
function score(A){const d=new Uint8Array(1<<A.length);for(let s=d.length-1;s>=0;s--)for(const a of A)if((s|a)!==s)d[s]=Math.max(d[s],1+d[s|a]);return d[0];}
function close(A,S){for(;;){let U=S;for(const a of A){const x=a&~S;if(x&&!(x&(x-1)))U|=x;}if(U===S)return S;S=U;}}
const edge=(G,x,y)=>{G[x]|=1<<y;G[y]|=1<<x;};
const valid=G=>G.every((a,i)=>pop(a)>=2&&G.slice(i+1).every(b=>pop(a&b)<=1));
function ext(G,x,y,k){const A=[...G,...Array(k).fill(0)],n=G.length;edge(A,x,n);for(let j=1;j<k;j++)edge(A,n+j-1,n+j);edge(A,n+k-1,y);return A;}
let cases=0,lifts=0,admissible=0;const gain3=Array(8).fill(0);let sharp;
const test=(G,x,y,k,z,seeds)=>{const n=G.length,A=ext(G,x,y,k);
 const lo=k-(k%2?1:2), hi=score(A)-z;
 assert(hi>=lo);cases++;
 for(const s of seeds){const t=s|(1<<n)|(k%2?0:1<<(n+k-1));assert.equal(close(A,t),(1<<(n+k))-1);lifts++;}
 if(k===3&&valid(G)&&valid(A)){admissible++;gain3[hi]++;if(hi===2&&!sharp)sharp={G,x,y,z,after:score(A)};}
};
for(let n=2;n<=5;n++){
 const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);const all=(1<<n)-1;
 for(let s=0;s<1<<E.length;s++){
  const G=Array(n).fill(0);
  for(let j=0;j<E.length;j++)if(s>>j&1)edge(G,...E[j]);
  const z=score(G),seeds=Array.from({length:all+1},(_,i)=>i).filter(i=>pop(i)===n-z&&close(G,i)===all);
  assert(seeds.length);
  for(const [x,y] of E)for(let k=1;k<=5;k++)test(G,x,y,k,z,seeds);
 }
}
for(let n=6;n<=9;n++){let G=Array(n).fill(0);for(let j=0;j<n;j++)edge(G,j,(j+1)%n);
 const z=score(G),all=(1<<n)-1,seeds=Array.from({length:1<<n},(_,i)=>i).filter(i=>pop(i)===n-z&&close(G,i)===all);
 for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)for(let k=1;k<=5;k++)test(G,x,y,k,z,seeds);
}
assert(sharp);
console.log({cases,lifts,admissible,gain3,sharp});
