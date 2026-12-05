'use strict';
const assert=require('node:assert/strict');
const P=101;const f=x=>(x%P+P)%P;
const inv=x=>{for(let k=1;k<P;k++)if(f(k*x)===1)return k;throw Error('zero pivot');};
let state=16457;const rand=n=>(state=(Math.imul(state,1664525)+1013904223)>>>0)%n;
function alg(A){const n=A.length,m=A[0].length;const B=A.map(x=>x.slice());const R=[];let total=0,added=0,peak=0;while(true){const L=B.map(x=>x.reduce((a,b)=>a+(b!==0),0));const M=L.reduce((a,b)=>a+b,0);if(!M)break;peak=Math.max(peak,M);let i=L.indexOf(Math.min(...L.filter(Boolean)));let j=B[i].findIndex(Boolean);const d=inv(B[i][j]),x=B.map(a=>a[j]),y=B[i].map(a=>f(a*d));const area=x.filter(Boolean).length*y.filter(Boolean).length;assert(area<=M);total+=area;
 for(let u=0;u<n;u++)for(let v=0;v<m;v++){const z=B[u][v];B[u][v]=f(z-x[u]*y[v]);added+=+(z===0&&B[u][v]!==0);}
 assert(B[i].every(x=>!x)&&B.every(x=>!x[j]));
 assert(B.flat().filter(Boolean).length<=2*M);R.push([x,y]);}
 for(let i=0;i<n;i++)for(let j=0;j<m;j++)assert.equal(f(R.reduce((s,[x,y])=>s+x[i]*y[j],0)),A[i][j]);
 const initial=A.flat().filter(Boolean).length;assert(total<=initial*(2**R.length-1));return {rank:R.length,added,peak};}
function independentRank(A){const B=A.map(x=>x.slice());let r=0;for(let j=0;j<B[0].length;j++){const k=B.findIndex((x,i)=>i>=r&&x[j]);if(k===-1)continue;[B[r],B[k]]=[B[k],B[r]];const d=inv(B[r][j]);for(let i=r+1;i<B.length;i++){const q=f(B[i][j]*d);for(let w=j;w<B[i].length;w++)B[i][w]=f(B[i][w]-q*B[r][w]);}r++;}return r;}
let added=0,ranks=0;
for(let z=0;z<350;z++){const n=2+rand(9),m=2+rand(9),k=rand(6);
const U=Array.from({length:n},()=>Array.from({length:k},()=>f(rand(13)-6)));
const V=Array.from({length:k},()=>Array.from({length:m},()=>f(rand(13)-6)));
const A=U.map(x=>Array.from({length:m},(_,v)=>f(x.reduce((s,h,i)=>s+h*V[i][v],0))));
const t=alg(A);assert.equal(t.rank,independentRank(A));assert(t.rank<=k);added+=t.added;ranks+=t.rank;}
const C=[[1,1,0],[1,0,1],[0,1,1]];const t=alg(C);assert(t.added>0);added+=t.added;
assert.equal(t.rank,3);
console.log(JSON.stringify({random:350,forcedFill:1,filledZeros:added,pivotRanks:ranks,field:P}));

function sortedSparse(A){
const nz=a=>a.filter(Boolean).length;
const R=[];let filled=0,rank=0,checkedCoordinates=0;
const sorted=A.map((a,i)=>[i,nz(a)]).sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
const factors=A.map(()=>[]);
for(const [i,d] of sorted){if(!d)continue;
const row=new Map(A[i].flatMap((z,j)=>z?[[j,z]]:[]));
let coefficients=Array(R.length).fill(0);
for(const {p,e,C} of R){const q=row.get(p)||0;if(!q)continue;
for(const [j,v] of e){const t=f((row.get(j)||0)-q*v);if(t)row.set(j,t);else row.delete(j);}
for(let j=0;j<C.length;j++)coefficients[j]=f(coefficients[j]+q*C[j]);
}
if(row.size){const [p,z]=row.entries().next().value;const a=inv(z);const e=new Map([...row].map(([j,v])=>[j,f(a*v)]));
R.push({original:A[i],p,e,C:[...coefficients.map(x=>f(-a*x)),a]});
coefficients=[...coefficients.map(()=>0),1];}
factors[i]=coefficients;
}
assert.equal(R.length,independentRank(A));let area=0;
for(let i=0;i<A.length;i++){let N=0;for(let j=0;j<A[i].length;j++){
const vals=factors[i].map((v,k)=>f(v*R[k].original[j]));
const a=vals.filter(Boolean).length;N+=a;
assert.equal(f(vals.reduce((x,y)=>x+y,0)),A[i][j]);filled+=+(a>0&&!A[i][j]);checkedCoordinates++;
}assert(N<=R.length*nz(A[i]));area+=N;}
return {filled,area,rank:R.length,checkedCoordinates};
}
let fills=0,checked=0,area=0; const S=[[1,1,0],[0,1,1],[1,0,100]];
const cases=[S];for(let i=0;i<501;i++){const n=1+rand(13),m=1+rand(13);
cases.push(Array.from({length:n},()=>Array.from({length:m},()=>rand(7)<5?0:f(rand(13)-6))));}
for(const A of cases){const z=sortedSparse(A);fills+=z.filled;checked+=z.checkedCoordinates;area+=z.area;}
assert(sortedSparse(S).filled>0);
console.log(JSON.stringify({sortedCases:cases.length,filled: fills,coordinateChecks:checked,rectangleArea:area}));
