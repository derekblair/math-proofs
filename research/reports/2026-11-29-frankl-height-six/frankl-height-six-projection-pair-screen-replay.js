function auditProjection(closed,n,stats){
  const sets=[...closed].sort((a,b)=>a-b),universe=(1<<n)-1;
  if(!closed.has(0)||closed.has(universe))return;
  for(const a of sets)for(const b of sets)if(!closed.has(a&b))return;
  const count=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
  const ranks=new Map();
  for(const x of sets){
    let r=0;
    for(const y of sets){
      if(y>=x)break;
      if((x&y)===y)r=Math.max(r,ranks.get(y)+1);
    }
    ranks.set(x,r);
  }
  const allSingletons=Array.from({length:n},(_,i)=>closed.has(1<<i)).every(Boolean);
  const original=sets.map(x=>universe^x);
  for(let p=0;p<n;p++){
    const bp=1<<p,without=universe^bp;
    const matches=sets.filter(x=>(x&bp)&&closed.has(x^bp));
    const projected=new Set(original.map(x=>x&without));
    if(projected.size!==sets.length-matches.length)throw Error("projection size");
    for(let q=0;q<n;q++){
      if(p===q)continue;
      const bq=1<<q,query=bp|bq,containers=sets.filter(x=>(x&query)===query);
      const presentPairs=matches.filter(x=>x&bq);
      const hull=containers.length?containers.reduce((a,b)=>a&b):null;
      const supports=hull!==null&&closed.has(hull^bp);
      if(Boolean(presentPairs.length)!==supports)throw Error("support equivalence");
      const before=original.filter(x=>x&bq).length;
      const after=[...projected].filter(x=>x&bq).length;
      if(after!==before-matches.length+presentPairs.length)throw Error("frequency identity");
      if(allSingletons&&hull!==null&&ranks.get(hull)<=3){
        const rank=ranks.get(hull);
        if(supports&&rank===2&&count(hull)!==2)throw Error("long line deletion");
        if(supports&&rank===3&&ranks.get(hull^bp)!==2)throw Error("apex deletion");
        if(supports&&rank===3&&count(hull)>=4&&closed.has(hull^bq))throw Error("mutual apex");
        if(supports&&rank===3)stats.apex++;
      }
      stats.pairs++;
      if(supports)stats.supports++;
      if(2*after>projected.size)stats.majorities++;
    }
  }
  stats.families++;
}


function stats(){return {families:0,pairs:0,supports:0,majorities:0,apex:0};}
const exact=stats();
for(let n=2;n<=4;n++){
  const r=(1<<n)-2;
  for(let mask=0;mask<(1<<r);mask++){
    const family=new Set([0]);
    for(let x=1;x<=r;x++)if(mask&(1<<(x-1)))family.add(x);
    auditProjection(family,n,exact);
  }
}
const generated=stats();
let seed=576841;
function random(max){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  return (seed>>>8)%max;
}
for(let sample=0;sample<900;sample++){
  const n=5+random(7),U=(1<<n)-1,family=new Set([0]);
  const allSingletons=sample%2===0;
  for(let i=0;i<n;i++)if(allSingletons||random(4)===0)family.add(1<<i);
  for(let i=0;i<17;i++){
    const m=1+random(n-1);let x=0;
    for(let j=0;j<m;j++)x|=1<<random(n);
    if(x!==U)family.add(x);
  }
  let changed=true;
  while(changed){
    changed=false;
    for(const a of family)for(const b of family){
      if(family.has(a&b))continue;
      family.add(a&b);changed=true;
    }
  }
  auditProjection(family,n,generated);
}
const fixtures=stats();
const fano=new Set([0]);
for(let p=0;p<7;p++)fano.add(1<<p);
for(let p=1;p<=7;p++)for(let q=p+1;q<=7;q++)fano.add((1<<(p-1))|(1<<(q-1))|(1<<((p^q)-1)));
auditProjection(fano,7,fixtures);
if(fixtures.supports!==0)throw Error("Fano exclusions");
const cycle=new Set([0]);
for(let p=0;p<9;p++)cycle.add(1<<p);
for(const [p,others] of [[0,[1,3,4]],[1,[2,5,6]],[2,[0,7,8]]]){
  const line=others.reduce((s,b)=>s|(1<<b),0);
  cycle.add(line);cycle.add(line|(1<<p));
}
auditProjection(cycle,9,fixtures);
for(const [p,q] of [[0,1],[1,2],[2,0]]){
  const bits=(1<<p)|(1<<q),c=[...cycle].filter(x=>(x&bits)===bits).reduce((a,b)=>a&b);
  if(!cycle.has(c^(1<<p))||cycle.has(c^(1<<q)))throw Error("directed cycle fixture");
}
console.log({exact,generated,fixtures});
