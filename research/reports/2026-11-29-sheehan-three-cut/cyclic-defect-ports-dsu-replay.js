'use strict';
// Independent literal replay: arbitrary disjoint paths and cycles and DSU.
let seed=9812829,random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
const maskBit=(m,i)=>(m>>>i)&1;
let fixtures=0,checked=0,successes=0;
for(let test=0;test<48;test++){
  const s=3+random(8), n=12*s+4; const cs=[],intEdges=[];
  let next=0;
  while(next<s){
    const len=1+random(s-next);const cyclic=len>=3&&random(3)!==0;
    const w=Array.from({length:4*len},(_,i)=>[next+Math.floor(i/4),i%4]);
    for(let j=0;j<len-1+(cyclic?1:0);j++){
      const p=4*j+3,q=(p+1)%w.length;
      [w[p],w[q]]=[w[q],w[p]];
      intEdges.push([next+j,next+((j+1)%len)]);
    }
    const t=random(w.length);cs.push(...w.slice(t),...w.slice(0,t));next+=len;
  }
  const parity=[0,1,0,1,0,1,1,0], v=Array.from({length:s},()=>[]);
  let free=0;for(const [i,j] of cs){const a=free+((parity[2*j]-free)&1);v[i][2*j]=a;v[i][2*j+1]=a+1;free=a+2;}
  if(free>=n)throw Error('wrap used');
  const removed=new Map(), atoms=v.map((w,i)=>{
    for(let j=0;j<4;j++)removed.set(w[2*j],i);
    return [[w[1],w[3]],[w[2],w[4]],[w[5],w[6]],[w[0],w[7]]];
  });
  const match=atoms.flat(),used=new Set(match.flat());
  if(used.size!==8*s||match.some(([a,b])=>((a^b)&1)!==0))throw Error('bad template');
  const remainder=p=>Array.from({length:n/2},(_,i)=>2*i+p).filter(v=>!used.has(v));
  const e=match.filter(([a])=>a%2===0),o=match.filter(([a])=>a%2!==0);
  const u=remainder(0),b=[e[0].concat(u[0]),e.slice(1).flat().concat(u.slice(1)),o.flat().concat(remainder(1))];
  if(b.some((c,i)=>c.length<3||c.length%2!==(i===2?0:1))||new Set(b.flat()).size!==n)throw Error('bad factors');
  for(let m=0;m<(1<<s);m++){
    const uf=Array.from({length:n},(_,i)=>i),degs=Array(n).fill(0);
    function root(i){while(uf[i]!==i)i=uf[i];return i;}
    let nc=n;function edge(i,j){degs[i]++;degs[j]++;const a=root(i),b=root(j);if(a!==b){uf[a]=b;nc--;}}
    for(let i=0;i<n;i++)if(!removed.has(i)||!maskBit(m,removed.get(i)))edge(i,(i+1)%n);
    for(let i=0;i<s;i++)if(maskBit(m,i))for(const [a,b] of atoms[i])edge(a,b);
    if(degs.some(x=>x!==2))throw Error('not degree two');
    let nS=0,eS=0;for(let i=0;i<s;i++)nS+=maskBit(m,i);
    for(const [a,b] of intEdges)eS+=maskBit(m,a)&maskBit(m,b);
    if(nc!==1+2*(nS-eS))throw Error('wrong component count');
    checked++;if(nc===1&&m)successes++;
  }
  fixtures++;
}
console.log(JSON.stringify({fixtures,checked,successes}));