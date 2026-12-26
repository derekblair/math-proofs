const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r;}return a;};
const mulq=([a,b],[c,d])=>[a*c-5n*b*d,a*d+b*c+5n*b*d];
function wpow(n){let a=[0n,1n],z=[1n,0n];while(n){if(n%2)z=mulq(z,a);n=Math.floor(n/2);if(n)a=mulq(a,a);}return z;}
function qcontent(p){
 if(p===2)return 2n;
 const s=(p-1)/2,j=p%5, [a,b]=wpow(s),d=(s+(j===2||j===4?1:0))%2?-1n:1n;
 return j===2||j===3?gcd(a-3n*d,b+d):gcd(a-d,b);
}
function plist(N){const z=new Uint8Array(N+1),out=[];for(let p=2;p<=N;p++)if(!z[p]){out.push(p);for(let j=p*p;j<=N;j+=p)z[j]=1;}return out;}

function factorsAtMostThenRemaining(g, seen, p) {
  for (const t of seen) {
    if (t>p || g===1n) break;
    const z=BigInt(t);while(g%z===0n)g/=z;
  }
  return g;
}
function distinctPrimeFactors(g, lo) {
  const a=[];
  for (let t=BigInt(lo);t*t<=g;t++) if (g%t===0n) {
    a.push(t);while(g%t===0n)g/=t;
  }
  if (g>1n)a.push(g);return a;
}
const N = Number(process.argv[2] || 12000);
if(!Number.isSafeInteger(N)||N<2||N>20000) throw Error("use a bound between 2 and 20000");
const P=plist(N);let count=0,nontrivial=0,pairs=0,nonsquare=[];
for(const p of P) {
  if(p===5)continue;count++;
  const g=qcontent(p),n=BigInt(p);
  if(g===0n||g%n)throw Error("nonzero content and Frobenius control failed: "+p);
  if(g/n <= n)continue;
  const h=factorsAtMostThenRemaining(g/n,P,p);
  if(h===1n)continue;
  nontrivial++;
  for(const q of distinctPrimeFactors(h,p+1)){
    if(q===5n)continue;
    pairs++;
    const pq=n*q;
    if(pq*pq%5n!==1n)nonsquare.push([p,String(q)]);
  }
}
console.log(JSON.stringify({N,count,nontrivial,pairs,nonsquare}));

