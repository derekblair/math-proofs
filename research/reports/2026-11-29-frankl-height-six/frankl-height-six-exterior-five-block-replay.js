function auditFixture(b,stride,seedValue){
  let seed=seedValue;
  function rand(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m;}
  const H=7, block=[];
  let pos=3;
  for(let j=0;j<b;j++){
    let x=1<<pos++;
    if(stride&&rand(3)===0)x|=1<<pos++;
    block.push(x);
  }
  const low=1+rand(b-1),high=b-low,blockMask=(1<<b)-1;
  const ground=(1<<pos)-1,Q=block.slice(0,low).reduce((s,a)=>s|a,rand(2));
  const D=new Set([0]);
  for(let j=0;j<b;j++)D.add(1<<j);
  for(let j=0;j<22;j++){
    let z=0;for(let k=0;k<1+rand(3);k++)z|=1<<rand(b);
    if(z!==blockMask)D.add(z);
  }
  const g=new Set([0,H,Q]);
  for(let j=0;j<pos;j++)g.add(1<<j);
  for(const z of D)g.add(block.reduce((m,x,j)=>(z&(1<<j))?m|x:m,H));
  let change=true;
  while(change){
    change=false;
    for(const x of g)for(const y of g)if(!g.has(x&y)){
      g.add(x&y);
      change=true;
    }
  }
  if(g.has(ground))return null;
  const sorted=[...g].sort((a,b)=>a-b),r=new Map();
  for(const x of sorted){
    let d=0;
    for(const y of sorted){
      if(y>=x)break;
      if((x&y)===y)d=Math.max(d,r.get(y)+1);
    }
    if(d>5)return null;
    r.set(x,d);
  }
  if(r.get(H)!==2||r.get(Q)>3)return null;
  const A=sorted.filter(x=>(x&H)===H);
  const size=x=>{let d=0;for(;x;x&=x-1)d++;return d;};
  const hi=block.slice(low).reduce((s,a)=>s|a,0);
  let total=0,touch=0,multi=0;
  for(let j=0;j<low;j++){
    const first=block[j];
    const fiber=A.filter(x=>(x&first)===first);
    const zero=fiber.filter(x=>!(x&hi));
    if(zero.length>low+1)throw Error("zero high trace bound");
    if((Q&H)&&zero.length>2)throw Error("trace through two points");
    const choices=new Set(zero.map(x=>x&Q));
    if(choices.size!==zero.length)throw Error("zero-high injection");
    for(const m of block.slice(low)){
      if(fiber.filter(x=>(x&m)===m).length>b)throw Error("joint block cap");
    }
    if(fiber.length>high*b+low+1)throw Error("total fiber");
    total++;
    if(Q&H)touch++;
    if(size(first)>1)multi++;
  }
  return {samples:1,total,touch,multi};
}


const counts={samples:0,total:0,touch:0,multi:0};
for(let s=0;s<1800;s++){
  const row=auditFixture(4+(s%7),s%4!==0,10973+3121*s);
  if(row)for(const k of Object.keys(counts))counts[k]+=row[k];
}
const mul=([a,b],[c,d])=>[a*c,b*d],add=([a,b],[c,d])=>[a*d+b*c,b*d],neg=([a,b])=>[-a,b];
const less=([a,b],[c,d])=>a*d<c*b;
const n=64000000n,alpha=[5n,32n],cap=[401n,100n],ratio=[1001n,1000n],k=[27n,32n];
const lossBase=mul(mul(cap,ratio),[32n,27n]);
const loss=mul(lossBase,add(mul(mul(alpha,alpha),[1n,2n]),[n+1n,n*n]));
const lower=add(k,neg(loss));
if(!less([25n*n+32n,32n*n],lower))throw Error("exterior margin");
if(!less([4n,1n],mul(cap,[1996n,1999n])))throw Error("uniform cap");
if(!less([405n*5n,32n],[400n,6n]))throw Error("high block count");
if(!less([8n,27n],[25n**4n,32n**4n]))throw Error("frequency power");
console.log(counts);
