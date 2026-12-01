
const M=(s)=>s.length? s.slice(1).flatMap(t=>M(s.filter(x=>x!==s[0]&&x!==t)).map(m=>[[s[0],t],...m])):[[]];
const V=[0,1,2,3,4,5,6,7], A=M(V);
const E=(a,b)=>[Math.min(a,b),Math.max(a,b)];
const ord=(p,q)=>p[0]-q[0]||p[1]-q[1];
const norm=P=>JSON.stringify(P.slice().sort(ord));
const f=[0,5], B=[[1,2],[3,4],[6,7]];
const g=v=>v<3?0:v<5?1:2;
const O={1:[],2:[],3:[]};
for(let i of V)for(let j of V)if(i<j&&g(i)===0&&g(j)===2)O[1].push([[i,j]]);
for(let i of V)for(let j of V)if(i<j&&g(i)===g(j)&&g(i)!==1){
 const u=g(i)===0?2:0;
 for(let x of [3,4])for(let y of V)if(g(y)===u)O[2].push([E(i,j),E(x,y)]);}
for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)
  for(let u=5;u<8;u++)for(let v=u+1;v<8;v++) O[3].push([[i,j],[3,4],[u,v]]);
const conn=(P,Q)=>{if(P.length!==Q.length)return false;if(P.length===0)return true;
 let S=P.flat(), R=Q.flat();if(S.some(v=>!R.includes(v)))return false;
 let seen=new Set([S[0]]);
 for(let v of seen)for(let e of P.concat(Q))if(e.includes(v))seen.add(e.find(w=>w!==v));
 return seen.size===S.length;};
const splices=P=>!!O[P.length]?.some(Q=>conn(P,Q));
let states=[];
for(let b=0;b<256;b++){
 let S=V.filter(v=>b>>v&1),T=V.filter(v=>!(b>>v&1));
 if(S.length%2||S.length>4||S.length===4&&!(b&1))continue;
 for(let P of M(S))for(let Q of M(T)){
   let plant=norm(P)==norm([f])&&norm(Q)==norm(B);
   if(!plant&&(splices(P)||splices(Q)))continue;
   states.push({P,Q,plant});}}
states.sort((a,b)=>Number(b.plant)-Number(a.plant));
if(!states[0].plant)throw Error("missing plant");
const rows=[]; let plantHits=[];
for(let a=0;a<A.length;a++){
 let C=A[a], ps=Array.from({length:7},()=>0n);
 for(let i=0;i<states.length;i++){
  let {P,Q,plant}=states[i], S=P.flat();
  let L=C.filter(e=>e.every(v=>S.includes(v))), R=C.filter(e=>e.every(v=>!S.includes(v)));
  if(L.length+R.length!==4||!conn(P,L)||!conn(Q,R))continue;
  if(plant)plantHits.push(a);
  let mask=1n<<BigInt(i);ps[0]^=mask;
  for(let j=0,k=1;j<4;j++)for(let t=j+1;t<4;t++,k++)
   if(L.includes(C[j])===L.includes(C[t])) ps[k]^=mask;
 }
 rows.push(...ps);
}

const checks=[51,59,72,114,177,185,240,241,326,338,340,345,347,367,368,451,452];
const total=checks.reduce((acc,i)=>acc^rows[i],0n);
if(checks.some(i=>i%7===0)||total!==1n||states.length!==562||plantHits.length!==8) throw Error("certificate mismatch");
console.log({equations:rows.length, states:states.length, plantHits:plantHits.length, witnessRows:checks.length, total:String(total)});
