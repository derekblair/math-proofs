const assert=(x,m)=>{if(!x)throw Error(m)};
const parity=a=>{let p=0;while(a){a&=a-1n;p^=1;}return p};
const bit=i=>1n<<BigInt(i), mask=n=>bit(n)-1n;
function pairs(n){let out=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)out.push([i,j]);return out}
function pe(n,i,j){if(i>j)[i,j]=[j,i];let p=n+1;for(let a=0;a<i;a++)p+=n-a-1;return p+j-i-1}
function coeff(q,i){return Number((q>>BigInt(i))&1n)}
const qcache=new Map();
function qeval(q,n,x){let key=n+':'+q,c=qcache.get(key);if(!c){c={lin:(q>>1n)&mask(n),con:coeff(q,0),edges:pairs(n).filter(([i,j])=>coeff(q,pe(n,i,j))).map(([i,j])=>bit(i)|bit(j))};qcache.set(key,c)}let s=c.con^parity(c.lin&x);for(let e of c.edges)if((x&e)===e)s^=1;return s}
function fromFunction(n,fn){let c=fn(0n),q=BigInt(c),a=[];for(let i=0;i<n;i++){a[i]=fn(bit(i))^c;if(a[i])q|=bit(1+i)}
 for(let [i,j] of pairs(n))if(fn(bit(i)|bit(j))^c^a[i]^a[j])q|=bit(pe(n,i,j));return q}
function linComb(cols,x){let y=0n;for(let i=0;i<cols.length;i++)if(x&bit(i))y^=cols[i];return y}
function transform(q,n,offset,cols){return fromFunction(cols.length,u=>qeval(q,n,offset^linComb(cols,u)))}
function rows(q,n){let r=Array(n).fill(0n);for(let [i,j]of pairs(n))if(coeff(q,pe(n,i,j))){r[i]|=bit(j);r[j]|=bit(i)}return r}
function rank(R,n){let a=R.slice(),p=0;for(let i=0;i<n;i++){let j=a.findIndex((v,j)=>j>=p&&Boolean(v&bit(i)));if(j<0)continue;[a[p],a[j]]=[a[j],a[p]];for(let j=p+1;j<a.length;j++)if(a[j]&bit(i))a[j]^=a[p];p++}return p}
function qrank(q,n){return rank(rows(q,n),n)}
function polar(q,n){return q&~mask(n+1)}
function affineSolve(eq,n){let a=eq.slice(),pivot=[],p=0;for(let i=0;i<n;i++){let j=a.findIndex((v,j)=>j>=p&&Boolean(v&bit(i)));if(j<0)continue;[a[p],a[j]]=[a[j],a[p]];for(let j=0;j<a.length;j++)if(j!==p&&(a[j]&bit(i)))a[j]^=a[p];pivot.push(i);p++}
 for(let j=p;j<a.length;j++)if(a[j]===bit(n))return null;
 let off=0n;for(let j=0;j<p;j++)if(a[j]&bit(n))off|=bit(pivot[j]);
 let cols=[];for(let i=0;i<n;i++)if(!pivot.includes(i)){let v=bit(i);for(let j=0;j<p;j++)if(a[j]&bit(i))v|=bit(pivot[j]);cols.push(v)}
 return {off,cols}}
function basisPolar(Q,n){let map=new Map(),linear=[];for(let q of Q){while(polar(q,n)){let j=polar(q,n).toString(2).length-1;if(map.has(j))q^=map.get(j);else{map.set(j,q);break}}if(!polar(q,n)&&q)linear.push(q)}return {B:[...map.values()],linear}}
function span(B){let a=[0n];for(let b of B)a=a.concat(a.map(x=>x^b));return a}
function sparseWitness(B,H,n,R){let hs=span(H),D=Math.min(B.length,R*hs.length);
 function good(a){return hs.every(b=>qrank(a^b,n)>=R)}
 // Every witness has one with support <= R*|H|; search in increasing support size.
 for(let s=1;s<=D;s++){let ret=null;
  function rec(start,k,q){if(k===0){if(good(q))ret=q;return}for(let i=start;i<=B.length-k&&ret===null;i++)rec(i+1,k-1,q^B[i])}
  rec(0,s,0n);if(ret!==null)return ret;
 }
 return null}
function split(B,n,t){let H=[],last=null,R0=2*(t+2),prev=null;
 for(let i=t+1;i>=0;i--){let R=R0*3**i,before=H.length;
  if(R<=n){while(true){let a=sparseWitness(B,H,n,R);if(a===null)break;H.push(a);if(H.length>t)return null}}
  if(prev!==null&&before===H.length)last={H:H.slice(),R};
  prev=R;
 }
 if(last===null)throw Error("no gap");
 const hs=span(last.H),L=B.map(a=>{let hits=hs.filter(b=>qrank(a^b,n)<last.R);assert(hits.length===1,"low representative");return a^hits[0]});
 const LS=span(basisPolar(L,n).B);assert(LS.every(a=>qrank(a,n)<last.R),"bounded-rank complement");
 return {H:last.H,L,R:last.R}}
function bilinear(q,n,x,y){return qeval(q,n,x^y)^qeval(q,n,x)^qeval(q,n,y)^qeval(q,n,0n)}
let compressionWitnessChecks=0;
function core(L,n,R){let K=Array.from({length:n},(_,i)=>bit(i)),eq=[],steps=0,chosen=[],blocks=[];
 while(true){let a=L.find(q=>K.some((u,i)=>K.slice(i+1).some(v=>bilinear(q,n,u,v))));if(a===undefined)break;
   let uv=null;for(let i=0;i<K.length&&!uv;i++)for(let j=i+1;j<K.length;j++)if(bilinear(a,n,K[i],K[j])){uv=[K[i],K[j]];break}
   chosen.push(a);blocks.push(uv);eq.push(...rows(a,n));K=affineSolve(eq,n).cols;steps++;assert(2*steps<R,"compression matching bound")}
 // Construct a full-rank combination on chosen pair blocks by descending elimination.
 let w=0n;for(let i=steps-1;i>=0;i--){let basis=blocks.slice(i).flat();if(qrank(transform(w,n,0n,basis),basis.length)!==basis.length)w^=chosen[i];
   assert(qrank(transform(w,n,0n,basis),basis.length)===basis.length,"reverse nondegenerate witness");compressionWitnessChecks++}
 let cols=K.slice(),W=[];for(let i=0;i<n;i++)if(rank(cols.concat(bit(i)),n)>cols.length){cols.push(bit(i));W.push(bit(i))}
 assert(W.length+K.length===n&&W.length<=steps*(R-1),"core dimension");return {K,W}}
function walsh(q,n){if(!polar(q,n)){if(((q>>1n)&mask(n))!==0n)return 0n;return (coeff(q,0)?-1n:1n)*bit(n)}
 let [i,j]=pairs(n).find(([i,j])=>coeff(q,pe(n,i,j)));
 let rest=Array.from({length:n},(_,k)=>k).filter(k=>k!==i&&k!==j).map(bit);
 let p=fromFunction(n-2,u=>{let x=linComb(rest,u),c=qeval(q,n,x),a=qeval(q,n,x^bit(i))^c,b=qeval(q,n,x^bit(j))^c;return c^(a&b)});
 return 2n*walsh(p,n-2)}
function countDense(Q,n,t){let {B,linear}=basisPolar(Q,n),S=split(B,n,t);if(S===null)return null;
 let {K,W}=core(S.L,n,S.R),sum=0n;
 for(let y=0n;y<bit(W.length);y++){
  let off=linComb(W,y),eq=[];
  for(let q of S.L.concat(linear)){let p=transform(q,n,off,K);assert(!polar(p,K.length),"nonlinear residual");eq.push(((p>>1n)&mask(K.length))|(BigInt(coeff(p,0))<<BigInt(K.length)))}
  let a=affineSolve(eq,K.length);if(!a)continue;
  let offset=off^linComb(K,a.off),cols=a.cols.map(v=>linComb(K,v)),hs=S.H.map(q=>transform(q,n,offset,cols));
  let total=span(hs).reduce((s,q)=>s+walsh(q,cols.length),0n);assert(total%bit(hs.length)===0n,"Fourier denominator");sum+=total/bit(hs.length);
 }
 return {sum,high:S.H.length,core:W.length,R:S.R}}
let seed=17399;function rnd(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%m}
function randomQ(n){let q=0n;for(let i=0;i<n+1+n*(n-1)/2;i++)if(rnd(8)<3)q|=bit(i);return q}
function brute(Q,n){let c=0n;for(let x=0n;x<bit(n);x++)if(Q.every(q=>qeval(q,n,x)===0))c++;return c}
let tests=0,assignments=0,biasTests=0,decomp=0;
for(let z=0;z<300;z++){let n=2+rnd(9),Q=Array.from({length:1+rnd(5)},()=>randomQ(n));
 if(z%3===0){Q=Array.from({length:n-1},(_,i)=>bit(pe(n,0,i+1))|(rnd(2)?bit(1):0n))}
 let c=brute(Q,n);assignments+=2**n;if(c===0n)continue;let t=0;while(c*bit(t)<bit(n))t++;
 if(t>5)continue;let got=countDense(Q,n,t);assert(got&&got.sum===c,"count "+n+" "+c+" "+JSON.stringify(got?.high));tests++;if(got.high>0)decomp++;
 let q=Q[0],literal=0n;for(let x=0n;x<bit(n);x++)literal+=qeval(q,n,x)?-1n:1n;
 assert(walsh(q,n)===literal,"Walsh");biasTests++;
}
let n=28,high=0n;for(let i=2;i<n;i+=2)high|=bit(pe(n,i,i+1));
let Q=[high];for(let i=1;i<=5;i++)Q.push(bit(pe(n,0,i)));
let expected=(bit(26)+bit(13))+(bit(22)+bit(11))/2n;
let large=countDense(Q,n,2);assert(large&&large.sum===expected&&large.high===1,"large rank-gap");
console.log({tests,assignments,biasTests,decomp,large:{...large,sum:String(large.sum)},expected:String(expected)});

let n2=64,h1=0n,h2=0n;for(let i=4;i<34;i+=2)h1|=bit(pe(n2,i,i+1));for(let i=34;i<64;i+=2)h2|=bit(pe(n2,i,i+1));let Q2=[h1,h2,...[1,2,3].map(i=>bit(pe(n2,0,i)))];
let z=(bit(30)+bit(15))/2n, expected2=9n*z*z;
let large2=countDense(Q2,n2,3);assert(large2&&large2.sum===expected2&&large2.high===2,"two-high fixture");
console.log({large2:{...large2,sum:String(large2.sum)},expected2:String(expected2)});

let B=Array.from({length:4},(_,i)=>bit(pe(8,2*i,2*i+1)));let witness=sparseWitness(B,[],8,8);assert(witness&&qrank(witness,8)===8,"nontrivial sparse search");console.log({compressionWitnessChecks});
