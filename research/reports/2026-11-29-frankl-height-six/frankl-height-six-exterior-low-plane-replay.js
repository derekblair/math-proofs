
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const sub=([a,b],[c,d])=>add([a,b],[-c,d]);
const mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c];
const pow=([a,b],p)=>[a**p,b**p];
function lt([a,b],[c,d],name){if(a*d>=c*b)throw Error(name);}
const n=64000000n, one=[1n,1n], delta=[167n,1000n], k=sub(one,delta);
const ratio=[1001n,1000n], cap=[401n,100n];
const capLoss=div(mul(ratio,cap),k);
const sinf=sub(k,mul(capLoss,add(div(pow(delta,2n),[2n,1n]),[n+1n,n*n])));
lt([765n,1000n],sinf,"initial frequency");
lt(add(mul([4n,1n],delta),[2n,n]),sub([765n,1000n],[96n,1000n]),"proper lines per block");
lt(pow([68n,100n],3n),pow([765n,1000n],4n),"frequency power");
lt(mul([405n,1n],delta),[68n,1n],"high block threshold");
lt([1n,1n],mul([68n,1n],sub([1n,9n],[3n,2000n])),"low-points common containers");
const tq=mul([15n,16n],sub(div(pow([96n,1000n],2n),[2n,1n]),mul([8n,n],delta)));
lt([43n,10000n],tq,"quadratic t");
lt([333n,1000n],sub([1n,3n],[2n,10000n]),"common R ratio");
lt([142n,100000n],mul([333n,1000n],[43n,10000n]),"quadratic common R");
lt([141n,100000n],sub([142n,100000n],[n+1n,n*n]),"outside lower bound");
const coverRatio=div(ratio,[333n,1000n]);
const capPerK=add(one,add(div(delta,mul([2n,1n],k)),div([1n,n],k)));
lt(mul(coverRatio,capPerK),[331n,100n],"refined capacity ratio");
const penalty=mul([169n,100n],[141n,100000n]);
lt(add([2n,1000n],[2031n,100n*n]),penalty,"final contradiction");

const rng=seed=>m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m;};
const pop=x=>{let d=0;for(;x;x&=x-1)d++;return d;};
const inside=(x,y)=>(x&y)===x;
const counts={accepted:0,rankThree:0,nonsingleton:0,highInQ:0,nontrivialZero:0};
for(let seed=1;seed<=4200;seed++){
  const rand=rng(10973+3121*seed), H=7;
  const low=3+rand(6),high=rand(5), b=low+high, blocks=[];
  let pos=3;
  for(let j=0;j<b;j++){
    let a=1<<pos++;
    if(rand(3)===0)a|=1<<pos++;
    blocks.push(a);
  }
  const lowMask=blocks.slice(0,low).reduce((a,b)=>a|b,0);
  const highMask=blocks.slice(low).reduce((a,b)=>a|b,0);
  const Q=blocks.slice(low).reduce((a,b)=>rand(4)===0?a|b:a,lowMask);
  const outside=((1<<pos)-1)&~(Q|H), Rdomain=outside|H;
  const G=new Set([0,1,2,4,H,Q]);
  for(const a of blocks)G.add(H|a);
  for(let j=0;j<20;j++){
    let mask=0;for(let p=0;p<1+rand(3);p++)mask|=blocks[rand(b)];
    G.add(H|mask);
    let extra=(1<<rand(pos))|(1<<rand(pos));
    if(inside(extra,Rdomain)&&pop(extra&H)<=1)G.add(Q|extra);
  }
  let lastSize=-1;
  while(lastSize!==G.size){
    lastSize=G.size;
    for(const a of G)for(const b of G)G.add(a&b);
  }
  const F=[...G].sort((a,b)=>a-b), rank=new Map();
  for(const a of F){
    let h=0;
    for(const z of F){if(z>=a)break;if(inside(z,a))h=Math.max(h,rank.get(z)+1);}
    rank.set(a,h);
  }
  if(rank.get(H)!==2||rank.get(Q)>3||[...rank.values()].some(x=>x>5))continue;
  const A=F.filter(x=>inside(H,x)), RQ=F.filter(x=>inside(Q,x)&&!inside(H,x));
  counts.accepted++;
  if(rank.get(Q)!==3)continue;
  counts.rankThree++;
  if(Q&highMask)counts.highInQ++;
  const e=pop(outside), c=1+3+e+3*e+e*(e-1)/2;
  if(RQ.length>c)throw Error("R_Q capacity");
  if(!blocks.slice(0,low).every(x=>rank.get(x)===1))continue;
  if(blocks.slice(0,low).some(x=>pop(x)>1))counts.nonsingleton++;
  const lines=A.filter(x=>!(x&highMask)&&rank.get(x&Q)===2&&(x&Q)!==Q);
  const sizes=lines.map(x=>blocks.slice(0,low).filter(z=>inside(z,x)).length);
  const q=Math.min(...blocks.slice(0,low).map(z=>lines.filter(x=>inside(z,x)).length));
  if(q)counts.nontrivialZero++;
  if(sizes.reduce((a,z)=>a+z*(z-1),0)>low*(low-1)||2*lines.length<q*q)throw Error("line energy");
  for(const z of blocks.slice(0,low)){
    if(A.filter(x=>inside(z,x)).length>high*b+low+1)throw Error("fiber cap");
  }
}
console.log(counts);

for(let i=0n;i<50000n;i++){
  const N=64000000n+i*i;
  const assert=(b,m)=>{ if(!b) throw Error(m); };
  assert(20164n*N*N+142000n*N+2000000n<20180n*N*(N-82n), "common plane residual");
  assert(1009n*41n<41400n, "common plane averaging");
  assert(302n*N>284n*N && 216n*302n**4n>1000n**4n, "cubic common plane");
  assert(400n*N>12n*(32n*N+414n*N/1000n), "delta threshold");
  assert(8n*414n+21n*142n<32000n,"top blocks");
  assert(1000n*(716n*N-2000n)>500000n*N,"unsupported count");
  assert(716n*N-40002000n>715n*N && 710n*N+6000n<715n*N,"disjoint margins");
}
console.log({twoLineMarginCases:50000});
