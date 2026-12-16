"use strict";

const P=[];
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
 const v=[a,b,c];if(v.find(n=>n)===1)P.push(v);
}
const off=P.map(L=>P.map(x=>Boolean(L.reduce((s,p,i)=>s+p*x[i],0)%3)));
const bits=n=>{let t=0;for(;n;n&=n-1)t++;return t;};
const lines=m=>Array.from({length:13},(_,i)=>i).filter(i=>m>>i&1);
const normalize=v=>{const a=v.find(n=>n);return v.map(n=>n*a%3).join("");};
const pos=new Map(P.map((a,i)=>[a.join(""),i]));
const perms=[];
for(let n=0;n<3**9;n++){
 const c=Array.from({length:9},(_,i)=>Math.floor(n/3**i)%3);
 const det=c[0]*(c[4]*c[8]-c[5]*c[7])-c[1]*(c[3]*c[8]-c[5]*c[6])+c[2]*(c[3]*c[7]-c[4]*c[6]);
 if(!det||det%3===0||c.find(a=>a)!==1)continue;
 perms.push(P.map(v=>pos.get(normalize([0,1,2].map(k=>v.reduce((s,x,i)=>s+x*c[3*k+i],0)%3)))));
}
if(perms.length!==5616)throw Error("wrong PGL cardinality");
function orbits(k){
 const result=[],seen=new Set();
 for(let m=0;m<8192;m++)if(bits(m)===k&&!seen.has(m)){
  const L=lines(m);
  const orbit=new Set(perms.map(p=>L.reduce((s,l)=>s|(1<<p[l]),0)));
  if([...orbit].some(x=>seen.has(x)))throw Error("bad orbit partition");
  for(const q of orbit)seen.add(q);
  result.push({m,orbit});
 }
 return result;
}
const cap=[0n,1n,16n];
let factorial=2n;
for(let d=3;d<=6;d++){
 factorial*=BigInt(d);let n=0n;
 while((n+1n)**BigInt(d)<=factorial**9n)n++;
 cap.push(n);
}
function schedules(m,enhanced) {
 const L=lines(m);
 const R=P.map((_,i)=>P.map((_,j)=>L.filter(l=>off[l][i]&&off[l][j]).length));
 const result=[];
 for(const line of L){
  const colors=lines(8191).filter(x=>off[line][x]); // color coordinates in this target.
  const pairs=colors.map(x=>colors.map(y=>R[x][y]));
  const assigned=Array.from({length:512},(_,i)=>Array.from({length:9},(_,j)=>j).filter(j=>i>>j&1));
  const notAssigned=assigned.map(row=>assigned[511^row.reduce((m,k)=>m|(1<<k),0)]);
  const components=colors.map((_,i)=>{
   let S=1<<i,old;
   do{old=S;for(const j of assigned[S])for(let h=0;h<9;h++)if(pairs[j][h]===1)S|=1<<h;}while(old!==S);
   return S;
  });
  const memo=[];
  function solve(S){
   if(memo[S]) return memo[S];
   const other=notAssigned[S];
   const degrees=other.map(j=>Math.min(...assigned[S].map(i=>pairs[i][j])));
   const nonBinary=degrees.filter(x=>x>2).length;
   let best=other.length<=3?{cap:1n,steps:[],degree:degrees}:
    other.length<=7&&(enhanced?other.length+nonBinary<=7:nonBinary===0)?
    {cap:16n,steps:[],degree:degrees}:null;
   for(let i=0;i<other.length;i++){
    const c=other[i],d=degrees[i],tail=solve(S|components[c]),cost=cap[d]*tail.cap;
    if(!best||cost<best.cap)best={cap:cost,steps:[[colors[c],d],...tail.steps],degree:tail.degree};
   }
   return memo[S]=best;
  }
  for(let i=0;i<9;i++)result.push({line,anchor:colors[i],start:assigned[components[i]].map(j=>colors[j]),...solve(components[i])});
 }
 return result;
}

const sixExpected=new Map([
 [63,[468,4096n]],
 [126,[78,884736n]],
 [183,[936,55296n]],
 [187,[234,4096n]],
]);
const sevenExpected=new Map([
 [127,[78,226492416n]],
 [191,[936,226492416n]],
 [254,[468,660451885056n]],
 [439,[234,48922361856n]],
]);
const sixBound=new Map(), report=[];
function bestPlan(plans) {
 return plans.reduce((a,b)=>!a||b.cost<a.cost?b:a,null);
}
for(const o of orbits(6)){
 const L=lines(o.m);
 const schedule=bestPlan(schedules(o.m,true).map(p=>{
  const tail=L.filter(x=>x!==p.line);
  const pencil=P.some((_,i)=>tail.filter(l=>!off[l][i]).length===4);
  return {...p,tail:pencil?256n:16n,cost:p.cap*(pencil?256n:16n)};
 }));
 const expect=sixExpected.get(o.m);
 if(!expect||o.orbit.size!==expect[0]||schedule.cost!==expect[1]) throw Error("unexpected six result");
 for(const m of o.orbit)sixBound.set(m,schedule.cost);
 report.push({missing:L,masks:o.orbit.size,...schedule});
}
if(sixBound.size!==1716)throw Error("incomplete six-line coverage");
let totalSeven=0;
for(const o of orbits(7)){
 const schedule=bestPlan(schedules(o.m,true).map(p=>{
  const tail=sixBound.get(o.m^(1<<p.line));
  return {...p,tail,cost:p.cap*tail};
 }));
 const expect=sevenExpected.get(o.m);
 if(!expect||o.orbit.size!==expect[0]||schedule.cost!==expect[1]) throw Error("unexpected seven result");
 totalSeven+=o.orbit.size;
 report.push({missing:lines(o.m),masks:o.orbit.size,...schedule});
}
if(totalSeven!==1716)throw Error("incomplete seven-line coverage");
console.log(JSON.stringify(report,(_,x)=>typeof x==="bigint"?x.toString():x,2));
