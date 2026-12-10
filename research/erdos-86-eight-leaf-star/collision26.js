{
const d=8,V=Array.from({length:1<<d},(_,i)=>i);
const pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
const even=V.filter(x=>!(pop(x)%2));
const bits=new Map(even.map((x,i)=>[x,1n<<BigInt(i)]));
const nb=V.map(x=>Array.from({length:d},(_,i)=>x^(1<<i)));
const dist2=V.map(x=>even.filter(y=>pop(x^y)===2));
const sign=(x,y)=>pop(x&((x^y)-1))%2?-1:1;
function stats(H){
 const q=new Uint8Array(256);
 for(const x of H)for(const y of nb[x])q[y]++;
 const shared=V.filter(y=>q[y]>=2),pressure=shared.reduce((s,y)=>s+(q[y]>>1),0);
 return {q,shared,pressure};
}
function feasible(H,A){
 const {q,shared}=A;
 if(shared.some(x=>q[x]===4||q[x]>5))return false;
 const cones=H.map(x=>{
  const v=nb[x].filter(y=>q[y]>=2).map(y=>[shared.indexOf(y),sign(x,y),q[y]]);
  return {v,lo:nb[x].filter(y=>q[y]===1).length,e:v.filter(([i,s,k])=>k===2).length};
 });
 if(cones.some(o=>o.e%2))return false;
 for(let z=0;z<(1<<shared.length);z++){
  let okay=true;
  for(const {v,lo} of cones){
   let n=0,p=0;
   for(const [i,s,k] of v){const a=s*(z&(1<<i)?1:-1);if(k%2)p+=a;else n+=a;}
   if(n!==0||Math.abs(p)>lo||(p-lo)%2){okay=false;break;}
  }
  if(okay)return true;
 }
 return false;
}
function cover(H){
 let best=H.length;
 for(let z=0;z<(1<<H.length);z++){
  const k=pop(z);if(k>=best)continue;
  const R=H.filter((_,j)=>!(z&(1<<j)));
  if(R.every((x,j)=>R.slice(j+1).every(y=>pop(x^y)!==2)))best=k;
 }
 return best;
}
let frontier=new Map([[1n,[0]]]),summary={},examples={},detail=[];
while(frontier.size){
 let next=new Map();
 for(const [key,H] of frontier){
  const A=stats(H);
  const raw=H.length+"/"+A.pressure, rec=summary[raw]??={all:0,pass:0,covers:{}};
  rec.all++;
  if(feasible(H,A)){
   rec.pass++;
   const v=cover(H);rec.covers[v]=(rec.covers[v]??0)+1;
   const type=[H.length,A.pressure,v].join("/");
   if(!examples[type])examples[type]=H;
   detail.push({H,pressure:A.pressure,cover:v});
  }
  for(const x of new Set(H.flatMap(x=>dist2[x]))){
   const b=bits.get(x);if(key&b||next.has(key|b))continue;
   const p=A.pressure+nb[x].reduce((s,y)=>s+(A.q[y]&1),0);
   if(p<=6)next.set(key|b,H.concat(x).sort((a,b)=>a-b));
  }
 }
 console.log({size:frontier.values().next().value.length,n:frontier.size,next:next.size});
 frontier=next;
}
const expected={"1/0":[1,1],"2/2":[28,0],"3/4":[798,798],"4/4":[56,56],"4/6":[21840,0],"5/6":[2800,0]};
if(Object.keys(summary).length!==Object.keys(expected).length||Object.entries(expected).some(([k,[a,b]])=>summary[k]?.all!==a||summary[k]?.pass!==b)||detail.some(x=>x.pressure!==0&&x.pressure!==4))throw Error('unexpected collision census');
console.log({summary,examples});
}

