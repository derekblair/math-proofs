"use strict";
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const norm=([a,b])=>a*a+b*b;
function pow(z,e){let w=[1n,0n];while(e--)w=mul(w,z);return w;}
function root(n,e){let l=0n,r=1n<<BigInt(Math.ceil(n.toString(2).length/e));while(r-l>1n){let m=(l+r)/2n;if(m**BigInt(e)<=n)l=m;else r=m;}return l;}
function floor(a,b){return a/b-(a<0n&&a%b!==0n?1n:0n);}
const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
const small = [,,,...[3,4,5].map(e=>Array.from({length:7},(_,j)=>{
  const q=BigInt(j+1);
  return Array.from({length:2*j+3},(_,k)=>{const p=BigInt(k)-q; return [p,q,pow([p,q],e)];});
}).flat())];
const grid = [,,,...[3,4,5].map(e=>Array.from({length:33},(_,j)=>pow([BigInt(j-16),8n],e)))];
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function recover(K,e,Q){
  const hits=new Set();
  const test=(p,q,w)=>{
    if(q<=0n||q>Q||p < -q||p>q)return;
    const [x,y]=mul(K,w??pow([p,q],e));
    if(y===1n)hits.add(p+","+q+","+x);
  };
  for(const [p,q,w] of small[e]){if(q>Q)break;test(p,q,w);}
  if(Q<8n)return hits;
  let D=8n;
  while(D<32n*Q*Q)D*=2n;
  const evalAt=p=>mul(K,pow([p,D],e))[1];
  const approximations=new Set();
  for(let j=-16n;j<16n;j++){
    let a=j*D/8n,b=(j+1n)*D/8n;
    let fa=mul(K,grid[e][Number(j)+16])[1],fb=mul(K,grid[e][Number(j)+17])[1];
    if(!fa)approximations.add(a);
    if(!fb)approximations.add(b);
    if(!fa||!fb||(fa<0n)===(fb<0n))continue;
    while(b-a>1n){
      let m=(a+b)/2n,fm=evalAt(m);
      if(!fm){a=b=m;break;}
      if((fa<0n)===(fm<0n)){a=m;fa=fm;}else b=m;
    }
    approximations.add(a);
  }
  for(const z of approximations){
    let a=z,b=D,p0=0n,p1=1n,q0=1n,q1=0n;
    while(b){
      const c=floor(a,b);
      [a,b]=[b,a-c*b];
      [p0,p1]=[p1,c*p1+p0];
      [q0,q1]=[q1,c*q1+q0];
      if(q1>Q)break;
      test(p1,q1);
    }
  }
  return hits;
}
function egcd(a,b){
  if(!b)return[a,1n,0n];
  const [g,u,v]=egcd(b,a%b);
  return[g,v,u-(a/b)*v];
}
let positives=0,literal=0;
for(let e=3;e<=5;e++)for(let q=8n;q<=45n;q++)for(const p of [1n,-2n,3n]){
  const [a,b]=pow([p,q],e);
  let [g,u,v]=egcd(b,a);
  if(g!==1n&&g!==-1n)continue;
  const K=[u*g,v*g];
  const hits=recover(K,e,45n);
  const expected=new Set();
  for(let y=1n;y<=45n;y++)for(let x=-y;x<=y;x++){
    const [r,i]=mul(K,pow([x,y],e));literal++;
    if(i===1n)expected.add(x+","+y+","+r);
  }
  if(!hits.has(p+","+q+","+mul(K,pow([p,q],e))[0])||
     JSON.stringify([...hits].sort())!==JSON.stringify([...expected].sort()))throw Error("CF mismatch");
  positives++;
}
function* candidates(maxNorm){
  for(let b=1n;b*b<=maxNorm;b++)
    for(let a=0n;a*a+b*b<=maxNorm;a++)yield [a,b];
}
function forward(X){
  let leastT=null, calls=0, skippedRows=0, recoveredRowsWithHits=0;
  for(const e of [3,4,5]){
    const others=[3,4,5].filter(i=>i!==e);
    // If z has maximal norm, each fixed norm is at most X^(1/(e+itsExponent)).
    for(const a of candidates(root(X,e+others[0])))
      for(const b of candidates((()=>{
        const n=norm(a);
        const first=root(X/n**BigInt(others[0]),e+others[1]);
        const second=root(X/n**BigInt(e+others[0]),others[1]);
        return first<second?first:second;
      })())){
        const C=mul(pow(a,others[0]),pow(b,others[1]));
        const bound=root(X/norm(C),e);
        if(bound<norm(a)||bound<norm(b))continue;
        if(gcd(...C)!==1n){skippedRows+=4;continue;}
        for(const unit of units){
          calls++;
          const K=mul(C,unit);
          for(const entry of recover(K,e,root(bound,2))){
            const [p,q,x]=entry.split(",").map(BigInt);
            const n=p*p+q*q;
            if(x>0n&&n>=norm(a)&&n>=norm(b)&&n<=bound){
              if(x*x+1n>X) throw Error("candidate exceeds cutoff");
              if(leastT===null || x<leastT) leastT=x;
              recoveredRowsWithHits++;
            }
          }
        }
      }
  }
  return {calls,leastT:leastT===null?null:String(leastT),recoveredRowsWithHits,skippedRows};
}
function isCubefull(n){
  for(let p=2;p*p<=n;p++)if(n%p===0){
    let e=0;while(n%p===0){n/=p;e++;}if(e<3)return false;
  }
  return n===1;
}
for(const X of [2,100,10000,1000000,100000000]){
  const result=forward(BigInt(X)), expected=[];
  for(let x=1;x*x+1<=X;x++)if(isCubefull(x*x+1))expected.push(String(x));
  if((expected[0]??null)!==result.leastT)throw Error("full scan mismatch");
  console.log(JSON.stringify({X,...result}));
}
console.log(JSON.stringify({positives,literal}));

for(const x of process.argv.slice(2).length ? process.argv.slice(2) : ["1000000000000000"]){
  if(!/^[1-9][0-9]*$/.test(x))throw Error("cutoffs must be positive integers");
  console.log(JSON.stringify({X:x,...forward(BigInt(x))}));
}

