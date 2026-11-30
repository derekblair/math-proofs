function counts(P){
 const n=P.length,U=(1<<n)-1,levels=Array.from({length:n+1},()=>[]),E=new Map([[0,1]]);
 levels[0].push(0);
 for(let d=0;d<n;d++)for(const x of levels[d])for(let i=0;i<n;i++)if(!(x>>i&1)&&(P[i]&x)===P[i]){
  const z=x|1<<i;if(!E.has(z)){levels[d+1].push(z);E.set(z,0);}E.set(z,E.get(z)+E.get(x));
 }
 const B=new Map([[U,1]]), C=Array.from({length:n},()=>new Float64Array(n));
 for(let d=n-1;d>=0;d--)for(const x of levels[d]){
  let sum=0;for(let i=0;i<n;i++)if(!(x>>i&1)&&(P[i]&x)===P[i]){
    const c=B.get(x|1<<i)??0,w=E.get(x)*c;sum+=c;
    for(let y=x;y;){let b=y&-y;y^=b;C[31-Math.clz32(b)][i]+=w;}
  } B.set(x,sum);
 }
 return {N:E.get(U)??0,C};
}
function classify(P){
 const n=P.length,{N,C}=counts(P),A=[];
 for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)if(C[x][y]&&C[y][x]){
  if(2*C[x][y]===N)return {status:"half"};
  const [i,j]=C[x][y]<C[y][x]?[x,y]:[y,x];
  A.push([i,j,C[i][j]]);
 }
 if(!A.length)return {status:"chain"};
 A.sort((a,b)=>b[2]-a[2]);const q=A[0][2], failing=[];
 for(const [x,y,k] of A){
  if(3*k<N)return {status:"noGold",q,N,failing};
  if(2*k+A[0][2]<N)break; // only larger-first candidates are needed
  const Q=P.slice();Q[x]|=1<<y; // majority orientation y<x
  const Y=counts(Q);if(Y.N!==N-k)throw Error("majority branch");
  const iz=A.filter(([a,b,t])=>t<=k);
  let best=0,pair;
  for(const [a,b] of iz) if(Y.C[a][b]>best){best=Y.C[a][b];pair=[a,b];}
  if(best+2*k>=N)return {status:k===q?"top":"lower",q,N,witness:{x,y,k,best,pair},failing};
  failing.push({x,y,k,best,pair});
 }
 return {status:"noGold",q,N,failing};
}
let z=19918829;const rand=n=>{z^=z<<13;z^=z>>>17;z^=z<<5;return (z>>>0)%n;};
function widthTwo(m,n){
 const P=Array(m+n).fill(0);
 // Generate two monotone interleavings independently, then sort the endpoints in each row.
 function cut(){const a=[];let x=0,y=0;while(x<m||y<n){if(x===m||y<n&&rand(m-x+n-y)<n-y)y++;else{a.push(y);x++;}}return a;}
 const aa=cut(),bb=cut();
 for(let x=0;x<m;x++)for(let y=0;y<m;y++)if(y<x)P[x]|=1<<y;
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(y<x)P[m+x]|=1<<(m+y);
 for(let x=0;x<m;x++)for(let y=0;y<n;y++)if(y<Math.min(aa[x],bb[x]))P[x]|=1<<(m+y);
 else if(y>=Math.max(aa[x],bb[x]))P[m+y]|=1<<x;
 return P;
}
function sample(N){
 const bins={},failures=[],seen=new Set;
 for(let i=0;i<N;i++){let m=3+rand(7),n=3+rand(7),P=widthTwo(m,n),k=m+":"+P.join(",");if(seen.has(k))continue;seen.add(k);const r=classify(P);bins[r.status]=(bins[r.status]??0)+1;
 if(!["half","chain","top"].includes(r.status)&&failures.length<6)failures.push({m,n,P,r});
 }
 return {attempts:N,unique:seen.size,bins,failures};
}function samples(n,limit){
 const states=new Set,r={n,trial:limit,counts:{},failures:[],exactStates:0};
 for(let iter=0;iter<limit;iter++){
   const P=Array(n).fill(0),prob=12+rand(50);
   for(let y=0;y<n;y++)for(let x=0;x<y;x++)if(rand(100)<prob)P[y]|=1<<x;
   for(let y=0;y<n;y++)for(let x=y-1;x>=0;x--)if((P[y]>>x)&1)P[y]|=P[x];
   const k=P.join(",");if(states.has(k))continue;states.add(k);
   const q=classify(P);r.counts[q.status]=(r.counts[q.status]??0)+1;
   if(["lower","noGold"].includes(q.status)&&r.failures.length<4)r.failures.push({P,q});
 }
 r.exactStates=states.size;return r;
}
const small=sample(40000); if(small.failures.length)throw Error(JSON.stringify(small)); console.log(small);
z=19918829;
const cases=[]; for(let n=9;n<=12;n++){const o=samples(n,12000);if(o.failures.length)throw Error(JSON.stringify(o));cases.push(o);} console.log(cases);