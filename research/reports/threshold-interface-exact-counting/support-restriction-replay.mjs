import assert from 'node:assert/strict';
let rng=0x775f310a;
const rand=(m)=>((rng=(1664525*rng+1013904223)>>>0)>>>8)%m;
function choose(n,k){
 if(k<0||n<k||n<0)return 0n;
 k=Math.min(k,n-k);let b=1n;for(let j=1;j<=k;j++)b=b*BigInt(n-j+1)/BigInt(j);return b;
}
const frac=(a,b)=>Number(a*10n**12n/b)/1e12;
const pop=n=>{let k=0;for(;n;n&=n-1)k++;return k};
function sums(w,mask){
 const a=[0];for(let j=0;j<w.length;j++)if(mask>>j&1){const d=a.length;for(let i=0;i<d;i++)a.push(a[i]+w[j]);}return a;
}
let gates=0,restrictions=0,maskChecks=0,affineReplay=0,nonconstant=0,nonaffine=0,ties=0;
for(let t=0;t<112;t++){
 const n=5+t%6, k=1+t%Math.min(4,n),S=1+rand(n),w=Array(n).fill(0);
 for(let j=0;w.filter(Boolean).length<S;j++){let i=rand(n);w[i]=(rand(2)?1:-1)*(1+rand(12));}
 const theta=rand(71)-35,full=(1<<n)-1;let u=0n,v=0n;
 const active=Array(k+1).fill(0n), nonlinear=Array(k+1).fill(0n), tot=Array(k+1).fill(0n), den=Array(k+1).fill(0n);
 for(let I=0;I<=full;I++)if(pop(I)===k){
  const J=Array.from({length:n},(_,i)=>i).filter(i=>I>>i&1&&w[i]);const j=J.length;
  const o=sums(w,full^I), y=sums(w,I);
  const ymin=Math.min(...y),ymax=Math.max(...y);
  const si=J.reduce((acc,i)=>acc|1<<i,0);
  for(const z of o){
   const values=y.map(a=>Number(a+z>=theta));const nc=values.includes(0)&&values.includes(1);
   assert.equal(nc,z+ymin<theta&&theta<=z+ymax);
   const c=values[0],dy=Array.from({length:k},(_,l)=>values[1<<l]-c);
   const af=values.every((a,y)=>a===c+dy.reduce((r,d,l)=>r+(y>>l&1)*d,0));
   if(j<=1)assert(af);
   if(nc){u++;active[j]++;nonconstant++;}
   if(!af){v++;nonlinear[j]++;nonaffine++;}
   if(z+ymin===theta||z+ymax===theta)ties++;
   tot[j]++;restrictions++;affineReplay+=values.length;
  }
  den[j]++;maskChecks++;assert.equal(pop(si),j);
 }
 let eu=0n,ev=0n;
 for(let j=0;j<=k;j++){
  assert.equal(den[j],choose(S,j)*choose(n-S,k-j));
  assert.equal(tot[j],den[j]*(1n<<BigInt(n-k)));
  eu+=active[j];ev+=nonlinear[j];
 }
 assert.equal(u,eu);assert.equal(v,ev);gates++;
}
const ratios=[];
for(const [n,k] of [[64,4],[256,8],[1024,16],[4096,32],[16384,64]]){
 const s=n/k,den=choose(n,k),h=choose(s,2)*choose(n-s,k-2);
 const f=s-2, a=Math.ceil(s/2);
 const two=choose(f,a-1)+choose(f,a-2);
 const mass=frac(h*two,den*(1n<<BigInt(f)));
 ratios.push([n,k,s,mass*Math.sqrt(s)]);
 assert(16n*BigInt(s)*(h*two)**2n>(den*(1n<<BigInt(f)))**2n);
}
console.log(JSON.stringify({gates,restrictions,maskChecks,affineReplay,nonconstant,nonaffine,ties,ratios}));

// Exact synchronized-survival event: many distinct dense gates share a central slice.
let correlated=0,pairwise=0;
for(let core=4;core<=10;core++)for(let p=2;p<=4;p++){
 const B=p+1, m=Math.floor(core/2), all=(1<<p)-1;
 const g=(a,f,z)=>Number(B*f+pop(a&z)>=B*m+1);
 for(let a=1;a<=all;a++)for(let b=a+1;b<=all;b++){
  let distinct=false;
  for(let z=0;z<=all;z++)if(g(a,m,z)!==g(b,m,z)){distinct=true;break;}
  assert(distinct);pairwise++;
 }
 for(let k=2;k<=core;k++){
  const tot=1<<(core-k);let ct=0n;
  for(let mask=0;mask<tot;mask++){
   const f=pop(mask);
   if(f<=m-1&&f+k>=m+1){
    for(let a=1;a<=all;a++){
     assert.equal(g(a,f,all),0);assert.equal(g(a,f+k,0),1);
     correlated++;
    }ct++;
   }
  }
  let x=0n;for(let f=m+1-k;f<=m-1;f++)x+=choose(core-k,f);
  assert.equal(x,ct);
 }
}
console.log(JSON.stringify({correlated,pairwise}));
