'use strict';
const assert=require('node:assert/strict');
const all=n=>Array.from({length:n},(_,i)=>i);
const pop=m=>{let x=0;for(;m;m&=m-1)x++;return x};
const formula=(n,r)=>{if(n===0)return 0;let z=Infinity;for(let k=0;(1<<k)<2*n;k++){z=Math.min(z,r*k+Math.ceil(n/(1<<k))-r)}return z;};
const cat=[[],['x']];
function leaves(t){return [...t].filter(c=>c==='x').length;}
function children(t){
 assert(t!=='x');let h=0;
 for(let i=1;i<t.length-1;i++){if(t[i]==='(')h++;if(t[i]===')')h--;if(h===0)return [t.slice(1,i+1),t.slice(i+1,-1)];}
 assert.fail('malformed tree');
}
function parse(t,k=0){
 if(t==='x')return {m:1<<k,L:null,R:null,h:0};
 const [a,b]=children(t), L=parse(a,k),R=parse(b,k+leaves(a));return {m:L.m|R.m,L,R,h:1+Math.max(L.h,R.h)};
}
const opt=n=>{
 if(n===1)return 'x';
 const a=1<<Math.floor(Math.log2(n-1));
 return '('+opt(a)+opt(n-a)+')';
};
function cover(t,S){
 if(!(S&t.m))return 0;
 if((S&t.m)===t.m)return 1;
 return cover(t.L,S)+cover(t.R,S);
}
function marginal(t){
 if(!t.L)return [0];
 const x=marginal(t.L).concat(marginal(t.R)).sort((a,b)=>b-a);
 x[0]++;return x;
}
function tall(t,k){return (!t.L?0:Number(t.h>k)+tall(t.L,k)+tall(t.R,k));}
let trees=0, freeCuts=0, exactLevels=0;
for(let n=1;n<=11;n++){
 if(n>1){
  const next=new Set();
  for(let i=1;i<n;i++)for(const x of cat[i])for(const y of cat[n-i]){
   const q=x<y?'('+x+y+')':'('+y+x+')';next.add(q);
  }
  cat.push([...next].sort());
 }
 const best=all(n+1).map(()=>Infinity);
 const lim=1<<n;
 for(const q of cat[n]){
  const t=parse(q), delta=marginal(t), a=all(n+1).map(()=>0);
  const worst=all(n+1).map(()=>0);
  for(let r=1;r<=n;r++)a[r]=a[r-1]+delta[r-1];
  for(let S=0;S<lim;S++){
   const r=n-pop(S);worst[r]=Math.max(worst[r],cover(t,S));freeCuts++;
  }
  for(let k=0;k<=t.h;k++){
   const survive=delta.reduce((z,x)=>z+Math.max(0,x-k),0);
   assert.equal(survive,tall(t,k));
   assert(survive>=Math.ceil(n/(1<<k))-1);
   exactLevels++;
  }
  for(let r=0;r<=n;r++){
   assert.equal(r===0?1:a[r]-r+1,worst[r]);best[r]=Math.min(best[r],worst[r]);
  }
  trees++;
 }
 assert.deepEqual(best,all(n+1).map(r=>formula(n,r)));
 const t=parse(opt(n));for(let k=0;k<=t.h;k++)assert.equal(tall(t,k),Math.ceil(n/(1<<k))-1);
}
assert.deepEqual(cat.slice(1).map(x=>x.length),[1,1,1,2,3,6,11,23,46,98,207]);
let transitions=0;
function reps(t,S){if(!(S&t.m))return [];if((S&t.m)===t.m)return [t];return reps(t.L,S).concat(reps(t.R,S));}
for(let n=1;n<=10;n++){
 const t=parse(opt(n));for(let S=1;S<1<<n;S++)for(let R=S;R;R&=R-1){
  const next=S^(R&-R);assert(reps(t,next).every(u=>reps(t,S).some(v=>(u.m&~v.m)===0)));transitions++;
 }
}
let sh=2401153;
const rand=n=>{sh=(Math.imul(sh,1664525)+1013904223)>>>0;return sh%n;};
function coverage(n,N,E,excludePaid){
 const p=all(N).map(()=>0);
 for(let i=0;i<n;i++)p[N-n+i]=1<<i;
 for(let a=N-1;a>=0;a--)for(const [u,v,w] of E)if(u===a&&(!excludePaid||!w))p[a]|=p[v];
 return p;
}
function bound(n,r,w){
 return Math.max(Number(n>r),...all(Math.min(r,w)+1).map(k=>formula(n-k,r-k)-(w-k)));
}
function coverCases(n,N,E){
 const w=E.filter(x=>x[2]).length, full=coverage(n,N,E,0), F=coverage(n,N,E,1);
 const cap=all(n+1).map(()=>0);
 for(let S=0;S<1<<n;S++){
  const r=n-pop(S), cs=[...new Set(full.filter(v=>v&&(v&~S)===0))];
  const seen=new Set([0]),Q=[0],dist={0:0};
  for(let k=0;k<Q.length&&!seen.has(S);k++){
   const a=Q[k];for(const v of cs){const b=a|v;if(!seen.has(b)){seen.add(b);dist[b]=dist[a]+1;Q.push(b);}}
  }
  assert(seen.has(S));cap[r]=Math.max(cap[r],dist[S]);
 }
 for(let r=0;r<=n;r++)assert(cap[r]>=bound(n,r,w));
 if(w<=1)assert(Math.max(...cap)>=Math.ceil(n/2));
 if(w<=n)assert(Math.max(...cap)>=Math.ceil((n-w)/2));
 return cap;
}
let dags=0, one=0, states=0;
for(let n=2;n<=8;n++)for(let t=0;t<120;t++){
 const N=2*n+3, E=[];
 for(let i=1;i<N;i++)if(rand(5)!==0){const a=rand(Math.min(i,N-n));E.push([a,i,0]);}
 const w=t%6;
 while(E.filter(x=>x[2]).length<w){
  const a=rand(N-n),b=a+1+rand(N-a-1);
  if(!E.some(x=>x[0]===a&&x[1]===b))E.push([a,b,1]);
 }
 coverCases(n,N,E);dags++;states+=1<<n;if(w===1)one++;
}
// Explicit supporting control: a paid edge can improve a chosen cut even
// though one cannot improve the worst peak over all subsets.
const demo=[[0,1,0],[0,2,0],[1,3,0],[1,4,0],[2,5,0],[2,4,1]];
const f=coverage(3,6,demo,1),a=coverage(3,6,demo,0);
assert(!f.includes(6)&&a.includes(6));
assert.equal(Math.max(...coverCases(3,6,demo)),2);
const n=512;
const concrete=[0,1,8,32,64,128,256,512].map(r=>[r,formula(n,r),bound(n,r,4)]);
assert.deepEqual(concrete,[[0,1,1],[1,9,5],[8,48,44],[32,128,124],[64,192,188],[128,256,252],[256,256,254],[512,0,0]]);
console.log('unlabelled rooted binary trees, literal cuts, tail checks:',trees,freeCuts,exactLevels);
console.log('exact descendant-only transitions:',transitions);
console.log('arbitrary auxiliary DAG controls / one-paid / exact subset checks:',dags,one,states);
console.log('n=512: r / zero-wrap optimum / clipped four-wrap lower',JSON.stringify(concrete.map(([r,f,b])=>[r,f,Math.max(0,b)])));
console.log('PASS exact retirement shape and paid-anchor controls');
