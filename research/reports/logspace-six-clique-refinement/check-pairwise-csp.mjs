// Exact named-target arithmetic and finite pairwise-CSP reduction replay.
const B=1000000n;
if (35588n**16n*2n**77n<=B**16n || 52557n**16n*2n**68n<=B**16n)
  throw Error("alphabet term");
if ((1035588n*1052557n)**8n>=2n*(B*B)**8n)throw Error("geometric bracket");
if (9n**40n>=2n**127n || 1988n**802n<=1000n**802n*2n**795n)
  throw Error("unequal split");
let seed=217908, instances=0, comparisons=0, targets=0, witnessBits=0;
function rng(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n}
const seq=n=>Array.from({length:n},(_,i)=>i);
for(let example=0;example<210;example++){
  const widths=seq(6).map(()=>1+rng(2));
  const owner=widths.flatMap((w,i)=>Array(w).fill(i));
  const base=widths.map((_,i)=>widths.slice(0,i).reduce((a,b)=>a+b,0));
  const n=owner.length;
  const terms=seq(25+rng(20)).map(()=>{const x=rng(n),y=rng(n),table=seq(4).map(()=>rng(7)-3);return {x,y,table}});
  const pairs=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)pairs.push([a,b]);
  const grouped=pairs.map(()=>[]);
  for(const term of terms){
    let a=owner[term.x],b=owner[term.y];if(a===b)b=(a+1)%6;
    const pair=pairs.findIndex(([i,j])=>i===Math.min(a,b)&&j===Math.max(a,b));
    grouped[pair].push(term);
  }
  let best=-Infinity,optima=0;
  const vectors=new Map();
  for(let mask=0;mask<2**n;mask++){
    const direct=terms.reduce((s,{x,y,table})=>s+table[((mask>>>x)&1)+2*((mask>>>y)&1)],0);
    const parts=widths.map((w,i)=>(mask>>>base[i])&((1<<w)-1));
    const coords=grouped.map(ts=>ts.reduce((s,{x,y,table})=>{
      const a=owner[x],b=owner[y],u=(parts[a]>>>(x-base[a]))&1,v=(parts[b]>>>(y-base[b]))&1;
      return s+table[u+2*v];
    },0));
    if(coords.reduce((a,b)=>a+b,0)!==direct)throw Error("pairwise score");
    if(direct>best){best=direct;optima=1;}else if(direct===best)optima++;
    const key=coords.join(",");if(!vectors.has(key)) vectors.set(key,{value:direct, masks:[]});
    vectors.get(key).masks.push(mask);comparisons++;
  }
  let groupedBest=-Infinity,count=0,exampleClass;
  for(const {value,masks} of vectors.values()){
    if(value>groupedBest){groupedBest=value;count=masks.length;exampleClass=masks;}
    else if(value===groupedBest)count+=masks.length;
    targets++;
  }
  if(groupedBest!==best||count!==optima)throw Error("optimum count");
  for(let i=0;i<n;i++){
    const zeros=exampleClass.filter(mask=>!((mask>>>i)&1));
    exampleClass=zeros.length?zeros:exampleClass.filter(mask=>(mask>>>i)&1);
    if(!exampleClass.length)throw Error("bit fixing");
    witnessBits++;
  }
  if(exampleClass.length!==1)throw Error("witness");
  instances++;
}
if (instances!==210 || comparisons!==147520 || targets!==144529 || witnessBits!==1884) throw Error('fixture coverage changed');
console.log({instances,comparisons,targets,witnessBits});
