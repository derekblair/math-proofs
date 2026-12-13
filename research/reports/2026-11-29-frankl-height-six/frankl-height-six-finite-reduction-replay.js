
function check(ok,label){if(!ok)throw Error(label);}
const n0=10n**24n;
const binom2=x=>x*(x-1n)/2n;
check(40n*1000n<41n*989n,"fiber frequency ratio");
check(41n**3n*100n<70000n*99n,"line size contradiction");
check(70000n*70000n>1681n,"line gap to b");
check(4100n*4100n<70000n*70000n*64000000n,"s lower");
check(70000n**2n*10000000n**2n<=n0,"plane overlap");
check(40001n*200n<10000000n,"plane frequency");
check(400n*10000000n/200n-binom2(400n)>10000000n,"400-plane union");
check((2n+40n*n0/10000000n)*10000n<91n*n0,"one-plane cross count");
check(1181n*n0+1000n<2000n*n0-1000n,"two-plane exterior");
for(let m=3n;m<=399n;m++){
  const a=39999n,b=40000n;
  const q=m*m*a*a-2n*m*a*b,d=4n*b*b;
  check(q>0n,"second moment monotonic in t");
  check(1999999n*q*80n>=1000000n*d*(40n*m*(m-2n)-m),"second moment lower");
  check(5000000n*100n*80n*(m-2n)>2n*(5000000n*100n*m+5000000n*80n*9n*(m-1n)+100n*80n*binom2(m)),"second moment clash");
}
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const sub=(a,b)=>(a&b)===a;
const sizes={families:0,witnesses:0,transferChecks:0,linePairs:0,planePairs:0};
for(let trial=0;trial<2400;trial++){
  let seed=1343+trip(trial);
  function trip(x){return Math.imul(x,863)||1;}
  function rand(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%m;}
  const n=5+rand(10), U=(1<<n)-1, leaves=[];
  const roots=2+rand(n-2);
  for(let j=0;j<n;j++)leaves.push((1<<j)|(j>=roots?1<<rand(roots):0));
  const G=new Set([0,...leaves]);
  for(let j=0;j<18;j++){
    let x=0;for(let a=0;a<1+rand(4);a++)x|=leaves[rand(n)];
    if(x!==U)G.add(x);
  }
  for(const x of G)for(const y of G)G.add(x&y);
  const rows=[...G].sort((a,b)=>a-b), rank=new Map();
  for(const x of rows){
    let h=0;for(const y of rows){if(y>=x)break;if(sub(y,x))h=Math.max(h,rank.get(y)+1);}
    rank.set(x,h);
  }
  if([...rank.values()].some(v=>v>5))continue;
  sizes.families++;
  for(let j=0;j<n;j++){
    const y=1<<j;
    const incoming=leaves.map((x,i)=>[x,i]).filter(([x])=>sub(y,x));
    const z=incoming.length===1?y:1<<incoming.find(([,i])=>i!==j)[1];
    check(leaves.filter(x=>sub(z,x)).length===1,"light closure");
    sizes.witnesses++;
    for(const X of rows)if(!sub(y,X)){
      check(!sub(z,X),"outside witness");
      check(rows.filter(C=>sub(X|y,C)).length>=rows.filter(C=>sub(X|z,C)).length,"fiber transfer");
      sizes.transferChecks++;
    }
  }
  const lines=rows.filter(x=>rank.get(x)===2);
  for(const L of lines){
    const A=rows.filter(x=>sub(L,x));
    const atoms=A.filter(x=>rank.get(x)===3);
    if(!atoms.length||atoms.some((x,i)=>atoms.slice(i+1).some(y=>(x&y)!==L)))continue;
    const exterior=atoms.reduce((x,a)=>x|a,L);
    if(exterior!==U)continue;
    const projections=A.map(x=>atoms.reduce((m,a,i)=>sub(a,x)?m|(1<<i):m,0));
    if(new Set(projections).size!==A.length)continue;
    const K=Math.max(1,...rows.filter(x=>rank.get(x)===4&&sub(L,x)).map(x=>pop(projections[A.indexOf(x)])));
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
      check(pop(projections[i]&projections[j])<=K,"block pair intersection");
      sizes.linePairs++;
    }
  }
  const planes=rows.filter(x=>rank.get(x)===3);
  for(let i=0;i<planes.length;i++)for(let j=i+1;j<planes.length;j++){
    const union=planes[i]|planes[j];
    check(rows.filter(x=>sub(union,x)).length<=n-pop(union)+1,"pair plane capacity");
    sizes.planePairs++;
  }
}
console.log(sizes);
