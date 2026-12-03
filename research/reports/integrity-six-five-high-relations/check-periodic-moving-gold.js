// Exact search for a movable second Gold comparison, using parity turns.
const assert=require("node:assert/strict");
const I=[1n,0n,0n,1n], N0=[0n,0n,0n,0n];
const M=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const plus=(A,B)=>A.map((x,i)=>x+B[i]);
const sub=(A,B)=>A.map((x,i)=>x-B[i]);
function local(pred,x,z){
  const total=N0.slice(), patterns=Array.from({length:4},()=>N0.slice());
  function f(a,mask){
    if(a.length<pred.length){
      for(let j=0;j<pred.length;j++)if(!(mask>>j&1)&&(mask&pred[j])===pred[j])
        f([...a,j],mask|1<<j);
    }else{
      const cell=2*(a.indexOf(0)<a.indexOf(3))+(a.indexOf(2)<a.indexOf(4));
      const w=[1n,BigInt(a.at(-1)===z),BigInt(a[0]===x),BigInt(a.at(-1)===z&&a[0]===x)];
      for(let j=0;j<4;j++){total[j]+=w[j];patterns[cell][j]+=w[j];}
    }
  }
  f([],0);
  return [total,patterns];
}
function binary(l,r,p){
  while(l<r){const mid=l+Math.floor((r-l)/2);if(p(mid))r=mid;else l=mid+1;}
  return l;
}
function scanParity(count,n,lo,hi){
  if(n<=0||lo>hi)return -1;
  if(n===1)return lo<=count(0)&&count(0)<=hi?0:-1;
  const delta=k=>count(k+1)-count(k), a=delta(0),b=delta(n-2);
  function band(l,r,asc){
    const k=binary(l,r+1,asc ? i=>count(i)>=lo : i=>count(i)<=hi);
    return k<=r&&lo<=count(k)&&count(k)<=hi?k:-1;
  }
  if(a>=0n&&b>=0n)return band(0,n-1,true);
  if(a<=0n&&b<=0n)return band(0,n-1,false);
  const up=a<0n;
  const cut=binary(0,n-2,up?i=>delta(i)>=0n:i=>delta(i)<=0n);
  const left=band(0,cut,!up);
  return left>=0?left:band(cut,n-1,up);
}
function moving(count,n,lo,hi){
  for(let p=0;p<2;p++){
    const idx=scanParity(i=>count(2*i+p),Math.floor((n+1-p)/2),lo,hi);
    if(idx>=0)return 2*idx+p;
  }
  return -1;
}
function powers(T,n){
  const A=[I];
  for(let j=0;j<n;j++)A.push(M(A.at(-1),T));
  return A;
}
const [T,tab]=local([0,1,0,0,0],2,2);
assert.deepEqual(T,[60n,12n,12n,0n]);
assert.deepEqual(tab,[[10n,4n,0n,0n],[10n,0n,4n,0n],
                     [20n,8n,0n,0n],[20n,0n,8n,0n]]);
const A=powers(T,91);
for(let n=1;n<=91;n++)for(let k=0;k<n;k++){
  const lines=tab.map(Q=>M(M(A[k],Q),A[n-1-k])[0]);
  const e=lines.reduce((a,b)=>a+b,0n);
  assert.equal(lines.every((q,i)=>2n*q+lines[i^1]<=e),2*k===n-1);
}
const blocks=[
 [T,[plus(tab[2],tab[3]),plus(tab[1],tab[3])]],
 [[1n,1n,1n,0n],[[0n,1n,0n,0n],[1n,0n,0n,0n]]],
 [[6n,2n,2n,0n],[[3n,2n,0n,0n],[2n,0n,2n,0n]]],
 [[26n,8n,8n,2n],[[13n,0n,4n,2n],[4n,1n,2n,0n]]],
 [[4n,2n,2n,1n],[[2n,1n,1n,1n],[1n,2n,0n,1n]]],
 [[7n,2n,3n,4n],[[3n,1n,1n,3n],[2n,2n,1n,3n]]]
];
const v=[[1n,0n],[0n,1n],[1n,1n],[2n,11n],[17n,3n]];
let profiles=0, intervals=0, tested=0, evals=0;
for(const [T,Qlist] of blocks){
  const P=powers(T,180);
  for(const Q of Qlist)for(const n of [1,2,3,6,13,24,50,100,180])
  for(const L of v)for(const R of v){
    const total=M(M([L[0],L[1],0n,0n],P[n]),[R[0],0n,R[1],0n])[0];
    const count=k=>M(M(M(M([L[0],L[1],0n,0n],P[k]),Q),P[n-1-k]),[R[0],0n,R[1],0n])[0];
    const a=Array.from({length:n},(_,i)=>count(i));
    const bounds=[[0n,total],[total/3n,2n*total/3n],[total/2n,total/2n],
                  [a[Math.floor(n/2)],a[Math.floor(n/2)]],
                  [a[Math.floor(n/2)]+1n,a[Math.floor(n/2)]+1n],
                  [a[0]+1n,a[0]+total/100n]];
    for(const [lo,hi] of bounds){
      const k=moving(i=>{++evals;return count(i);},n,lo,hi);
      assert.equal(k>=0,a.some(q=>q>=lo&&q<=hi));
      if(k>=0)assert(a[k]>=lo&&a[k]<=hi);
      intervals++;tested+=n;
    }
    profiles++;
  }
}
// A fixed first answer conditions one period without changing any other copy.
let gold=0;
for(const [T,Qlist] of blocks)for(const [U,Rlist] of blocks)
for(let n=1;n<=5;n++)for(let m=1;m<=5;m++){
 const specs=[...Array(n).fill([T,Qlist]),...Array(m).fill([U,Rlist])];
 const N=n+m;
 let product=S=>S.reduce((a,b)=>M(a,b),I)[0];
 const base=specs.map(s=>s[0]), total=product(base);
 for(let i=0;i<N;i++)for(const q of specs[i][1]){
   const B=base.slice();B[i]=q;
   const p=product(B);
   if(2n*p<total)B[i]=sub(base[i],q);
   const h=product(B),lo=2n*h-total,hi=total-h;
   for(const [start,end] of [[0,Math.min(i,n)],[Math.min(i+1,n),n],
                              [n,Math.max(i,n)],[Math.max(i+1,n),N]]){
     if(start>=end)continue;
     for(let type=0;type<2;type++){
       const count=k=>{const row=B.slice();row[start+k]=specs[start][1][type];return product(row);};
       const k=moving(count,end-start,lo,hi);
       assert.equal(k>=0,Array.from({length:end-start},(_,i)=>count(i)).some(s=>lo<=s&&s<=hi));
       if(k>=0)assert(lo<=count(k)&&count(k)<=hi);
       ++gold;
     }
   }
 }
}
console.log({profiles,intervals,tested,evals,gold,centerPositions:91*92/2});

function literal(n,k) {
  const pred=[], query0=5*k, query1=5*k+3, query2=5*k+2, query3=5*k+4;
  for(let j=0;j<n;j++)for(let i=0;i<5;i++){
    let p=(1n<<BigInt(5*j))-1n;
    if(i===1)p|=1n<<BigInt(5*j);
    if(i===2&&j)p^=1n<<BigInt(5*(j-1)+2);
    pred.push(p);
  }
  const full=(1n<<BigInt(pred.length))-1n, memo=new Map();
  function go(mask){
    if(mask===full)return [1n,0n,0n,0n];
    if(memo.has(mask))return memo.get(mask);
    const r=[0n,0n,0n,0n];
    for(let i=0;i<pred.length;i++){
      const bit=1n<<BigInt(i);
      if((mask&bit)||(mask&pred[i])!==pred[i])continue;
      const flag=2*Number(i===query0&&!(mask>>BigInt(query1)&1n))+
        Number(i===query2&&!(mask>>BigInt(query3)&1n));
      go(mask|bit).forEach((q,j)=>r[j|flag]+=q);
    }
    memo.set(mask,r);return r;
  }
  return go(0n);
}
for(let n=1;n<=7;n++)for(let k=0;k<n;k++)
  assert.deepEqual(literal(n,k),tab.map(Q=>M(M(A[k],Q),A[n-1-k])[0]));
console.log("28 literal five-label-block posets");


function allRanges(count,n,lo,hi){
 if(!n||lo>hi)return [];
 if(n===1)return lo<=count(0)&&count(0)<=hi?[[0,0]]:[];
 const D=i=>count(i+1)-count(i),a=D(0),b=D(n-2);
 const band=(l,r,asc)=>{
  const u=binary(l,r+1,asc?i=>count(i)>=lo:i=>count(i)<=hi);
  const v=binary(l,r+1,asc?i=>count(i)>hi:i=>count(i)<lo)-1;
  return u<=v?[[u,v]]:[];
 };
 if(a>=0n&&b>=0n)return band(0,n-1,true);
 if(a<=0n&&b<=0n)return band(0,n-1,false);
 const up=a<0n,j=binary(0,n-2,up?i=>D(i)>=0n:i=>D(i)<=0n);
 const C=band(0,j,!up).concat(band(j,n-1,up));
 return C.length===2&&C[0][1]+1>=C[1][0]?[[C[0][0],C[1][1]]]:C;
}
let rangeProfiles=0,rangePositions=0;
for(const [U,Qlist] of blocks){
 const N=58,P=powers(U,N);
 for(const Q of Qlist)for(const L of v)for(const R of v){
  const w=[L[0],L[1],0n,0n],z=[R[0],0n,R[1],0n];
  const seq=Array.from({length:N},(_,k)=>M(M(M(M(w,P[k]),Q),P[N-1-k]),z)[0]);
  for(let p=0;p<2;p++){
   const a=seq.filter((_,k)=>k%2===p);
   for(const [lo,hi] of [[0n,a[13]],[a[13],a[13]],[a[2],a.at(-1)],[a[7]+1n,a[7]+49n]]){
    const C=allRanges(i=>a[i],a.length,lo,hi);
    assert(C.length<=2);
    for(let j=0;j<a.length;j++)assert.equal(C.some(([x,y])=>x<=j&&j<=y),lo<=a[j]&&a[j]<=hi);
    rangeProfiles++;rangePositions+=a.length;
   }
  }
 }
}
console.log({rangeProfiles,rangePositions});