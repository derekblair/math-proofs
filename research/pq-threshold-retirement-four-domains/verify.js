"use strict";
// Run: node verify.js. Exact small-integer arithmetic; all tested counts < 2^53.
const H=1<<12,U=H-1,r=31,pop=new Uint8Array(H);
for(let i=1;i<H;i++)pop[i]=1+pop[i&(i-1)];
const supports=[];
for(let i=U;i&&supports.length<512;--i)if(pop[i]===6)supports.push(i);
function count(mask){
  const d=pop[mask],n=1<<d,full=n-1;
  const bits=[];for(let t=mask;t;t&=t-1)bits.push(t&-t);
  const join=new Uint16Array(n);
  for(const raw of supports){
    let p=0;for(let j=0;j<d;j++)if(raw&bits[j])p|=1<<j;join[p]=p;
  }
  for(let b=1;b<n;b*=2)for(let z=b;z<n;z++)if(z&b)join[z]|=join[z^b];
  const L=[];for(let z=0;z<n;z++)if(join[z]===z)L.push(z);
  const up=Array.from({length:n},()=>[]),dn=Array.from({length:n},()=>[]);
  const arcs=[];let intoDead=0;
  for(let i=0;i<L.length;i++)for(let j=i;j<L.length;j++){
    const x=L[i],y=L[j];if((x&y)!==x)continue;
    up[x].push(y);dn[y].push(x);if(x===y)continue;
    const diff=x^y;
    let t=(diff-1)&diff;while(t&&join[x|t]!== (x|t))t=(t-1)&diff;
    if(!t){arcs.push([x,y]);if(y===full)intoDead++;}
  }
  const A=[new Float64Array(n).fill(1)],B=[new Float64Array(n).fill(1)];
  for(let j=1;j<=r;j++){
    const a=new Float64Array(n),b=new Float64Array(n);
    for(const x of L){
      for(const y of up[x])a[x]+=A[j-1][y];
      for(const y of dn[x])b[x]+=B[j-1][y];
    }
    A.push(a);B.push(b);
  }
  let e=0;for(const [x,y] of arcs)for(let j=0;j<r;j++)e+=A[j][y]*B[r-j-1][x];
  const v=A[r][0]-1;e-=intoDead;
  assert(Number.isSafeInteger(v)&&Number.isSafeInteger(e));
  return e-v+1;
}
function assert(ok){if(!ok)throw new Error("exact check failed");}
const c=[0];for(let m=1;m<H;m++)c.push(count(m));
assert(c[U]===13829212797798);
for(let a=1;a<H;a++)for(let b=a;b;b=(b-1)&a)assert(c[b]<=c[a]);
const C=Array.from({length:13},()=>new Float64Array(H).fill(Infinity));
let partitions=0;
function partition(remaining,score,j,support){
  if(!remaining){partitions++;if(score<C[j][support])C[j][support]=score;return;}
  const b=remaining&-remaining,S=remaining^b;
  for(let x=S;;x=(x-1)&S){partition(S^x,score+c[x|b],j+1,support);if(!x)break;}
}
for(let m=0;m<H;m++)partition(m,0,0,m);
assert(partitions===27644437);
for(let k=1;k<=12;k++)for(let m=0;m<H;m++) C[k][m]=Math.min(C[k][m],C[k-1][m]);
const best=new Float64Array(13).fill(Infinity),equalSize=new Float64Array(13).fill(Infinity);
const omitted=[0,0,0,0];
let placements=0,equalSizePlacements=0;
function enumerate(i,used) {
  if(i===12){
    placements++;const isbal=omitted.every(m=>pop[m]===3);
    if(isbal)equalSizePlacements++;
    for(let k=1;k<=12;k++){
      const b=C[k][U^omitted[0]]+C[k][U^omitted[1]]+C[k][U^omitted[2]]+C[k][U^omitted[3]];
      if(b<best[k])best[k]=b;if(isbal&&b<equalSize[k])equalSize[k]=b;
    }
    return;
  }
  const b=1<<i;
  for(let j=0;j<Math.min(4,used+1);j++){
    omitted[j]|=b;enumerate(i+1,Math.max(used,j+1));omitted[j]^=b;
  }
}
enumerate(0,0);
assert(placements===700075&&equalSizePlacements===15400);
const expected=[4769502372036,221557964,626052,137868,15360,11520,7680,3840,0,0,0,0];
assert(expected.every((w,i)=>w===best[i+1]));
assert(equalSize[2]===222296012);
const f5 = x=>(x%5+5)%5;
let secrets=0,interpolations=0;
for(let excluded=1;excluded<=4;excluded++){
  const support=[1,2,3,4].filter(i=>i!==excluded);
  for(let k=0;k<5;k++)for(const i of support){
    assert(new Set([0,1,2,3,4].map(u=>f5(k+i*u))).size===5);secrets++;
  }
  for(let outage=1;outage<=4;outage++){
    const live=support.filter(i=>i!==outage);assert(live.length>=2);
    for(let a=0;a<live.length;a++)for(let b=a+1;b<live.length;b++){
      const x=live[a],y=live[b],v=[1,2,3,4].find(v=>f5((y-x)*v)===1);
      for(let k=0;k<5;k++)for(let u=0;u<5;u++){
        assert(f5(v*(y*f5(k+x*u)-x*f5(k+y*u)))===k);interpolations++;
      }
    }
  }
}
let families=0,fibers=0;
const below=(a,b)=>(a&b)===a;
for(let g=1;g<=4;g++){
  const full=(1<<g)-1;
  for(let word=0;word<(1<<Math.max(0,full-1));word++){
    const L=[0];for(let k=1;k<full;k++)if(word>>(k-1)&1)L.push(k);L.push(full);
    const original=new Set(L);
    if(L.some(a=>L.some(b=>!original.has(a|b))))continue;
    families++;
    for(let S=1;S<=full;S++){
      const image=[...new Set(L.map(y=>y&S))];
      const lift=new Map(image.map(x=>[x,L.filter(y=>(y&S)===x).reduce((a,b)=>a|b,0)]));
      for(const x of image){
        assert(original.has(lift.get(x))&&(lift.get(x)&S)===x);
        for(const y of image)if(below(x,y))assert(below(lift.get(x),lift.get(y)));
      }
      fibers++;
    }
  }
}
console.log(JSON.stringify({partitions, placements,equalSizePlacements,families,fibers,secrets,interpolations,
  routingWords:expected,routingBytes:expected.map(x=>32*x),
  replicateEverywhereWords:C.slice(1).map(y=>4*y[U])},null,2));
