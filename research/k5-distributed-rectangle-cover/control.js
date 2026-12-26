'use strict';
const assert=require('node:assert/strict');
const edges=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);
let seed=276929;const r=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
function count(T,n){let z=0n;for(let i=0;i<n**5;i++){let k=i,x=[];for(let j=0;j<5;j++){x.push(k%n);k=Math.floor(k/n);}let p=1n;for(let e=0;e<10;e++){const[a,b]=edges[e];p*=BigInt(T[e][x[a]*n+x[b]]);}z+=p;}return z;}
function zeroTemplate(k,f){for(let z=0;z<k**5;z++){let y=z,x=[];for(let i=0;i<5;i++){x.push(y%k);y=Math.floor(y/k);}if(edges.every(([a,b])=>f(x[a],x[b])))return false;}return true;}
const join=(a,b)=>a!==b&&(a>=5||b>=5||(a+1)%5===b||(b+1)%5===a);
assert(zeroTemplate(7,join)); assert(!zeroTemplate(5,(a,b)=>a!==b));
let assertions=0,nonzero=0,overlap=0;
for(let i=0;i<165;i++){const n=1+r(4),k=i%3===0?7:4;
const f=i%3===0?join:(a,b)=>a!==b;
const labels=Array.from({length:5},()=>Array.from({length:n},()=>r(k)));
const R=edges.map(()=>Array(n*n).fill(0)),U=edges.map(()=>Array(n*n).fill(0));
for(let e=0;e<10;e++){const[a,b]=edges[e];for(let x=0;x<n;x++)for(let y=0;y<n;y++){const h=x*n+y;R[e][h]=r(11)-5;U[e][h]=i%5===0||f(labels[a][x],labels[b][y])?r(11)-5:0;overlap+=+(R[e][h]!==0&&U[e][h]!==0);}}
const A=R.map((row,e)=>row.map((v,h)=>v+U[e][h]));
const z=count(A,n), u=count(U,n);
if(i%5!==0){assert.equal(u,0n);assertions++;}
nonzero+=+(u!==0n);
let sum=u;for(let e=0;e<10;e++)sum+=count(A.map((a,j)=>j<e?U[j]:j===e?R[j]:a),n);
assert.equal(sum,z); assertions++;
}
assert(nonzero>0&&overlap>0);
console.log(JSON.stringify({fixtures:165,assertions,nonzeroResiduals:nonzero,overlappingCoordinates:overlap,templates:2}));
