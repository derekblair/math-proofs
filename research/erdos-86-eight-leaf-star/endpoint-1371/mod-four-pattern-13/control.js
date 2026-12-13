"use strict";

const weight=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const V=Array.from({length:256},(_,x)=>x);
const A=V.map(x=>Array.from({length:8},(_,j)=>[x^(1<<j),weight(x&((1<<j)-1))&1?-1:1]));
const reps=[[],[]], w=new Uint8Array(256), f=new Int8Array(256);
const lines=["---------+0+-+---+++---+-+--0+-+++-+--0-0-++++++-0++----+++-++--",
             "+---0-+--+-------+--+--+-0-+-+-----0------+-++-+--++--++++---+-0"];
for(const x of V) if(x<(x^15)) reps[weight(x)&1].push(x);
for(let p=0;p<2;p++)reps[p].forEach((x,i)=>{
 const y=x^15,s="-0+".indexOf(lines[p][i])-1;
 f[x]=s;
 let g=1;
 for(let j=0;j<8;j++) if(x>>j&1) g*=A[15][j][1];
 f[y]=g*s;
 w[x]=w[y]=s===0?1:0;
});
const raw=A.map(row=>row.reduce((n,[y,s])=>n+s*f[y],0));
const t=V.map(x=>raw[x]*f[x]);
if (V.some(x => w[x] && raw[x])) throw Error("Witness holes must have zero field");

function mod4System(holes, fields) {
 const bits=V.map(x=>1n<<BigInt(x));
 const pivots=Array(256).fill(0n);
 const rhs=Array(256).fill(0);
 const provenance=Array(256).fill(0n);
 let rank=0;
 for (const x of V) {
  let constant=-fields[x], row=0n, trace=bits[x];
  for (const [y,s] of A[x]) if(!holes[y]){
   row|=bits[y];
   constant+=s;
  }
  if(!holes[x] && (fields[x]&1)) row|=bits[x];
  if(constant%2) return {rank, consistent:false, parityVertex:x};
  let b=(constant/2)&1;
  for(let j=0;j<256&&row;j++) if(row&bits[j]) {
   if(!pivots[j]){
    pivots[j]=row;rhs[j]=b;provenance[j]=trace;rank++;
    row=0n;b=0;trace=0n;
   }else{
    row^=pivots[j];b^=rhs[j];trace^=provenance[j];
   }
  }
  if(b) return {rank,consistent:false,conflictingRows:V.filter(y=>trace&bits[y])};
 }
 return {rank,consistent:true};
}

function twoMomentsPossible(holes, fields) {
 for (const x of V) {
  const near=A[x].map(([y])=>y).filter(y=>!holes[y]);
  const minus=(near.length-fields[x])/2;
  const weighted=(near.reduce((a,y)=>a+fields[y],0)-(holes[x]?0:8))/2;
  if (!Number.isInteger(minus)||!Number.isInteger(weighted)||minus<0||minus>near.length)return false;
  let valid=false;
  for(let mask=0;mask<1<<near.length;mask++) if(weight(mask)===minus) {
   const sum=near.reduce((a,y,j)=>a+((mask>>j)&1)*fields[y],0);
   if(sum===weighted){valid=true;break;}
  }
  if(!valid)return false;
 }
 return true;
}

const fixed = mod4System(w, t);
if (!fixed.consistent || fixed.rank !== 224 || !twoMomentsPossible(w, t)) {
 throw Error("Published witness should pass both tests");
}
let swaps = 0, localPass = 0, additionalRejections = 0;
for (const x of V) for (let y = x + 1; y < 256; y++) {
 if (w[x] || w[y] || ((weight(x) ^ weight(y)) & 1) || ((t[x] ^ t[y]) & 1) || t[x] === t[y]) continue;
 swaps++;
 const u = t.slice();
 [u[x], u[y]] = [u[y], u[x]];
 if (!twoMomentsPossible(w, u)) continue;
 localPass++;
 if (!mod4System(w, u).consistent) additionalRejections++;
}
if (swaps !== 1080 || localPass !== 518 || additionalRejections !== 450) {
 throw Error("Unexpected control census");
}

// Check the short contradiction independently of elimination.
const fields = t.slice();
[fields[3], fields[51]] = [fields[51], fields[3]];
if (t[3] !== 4 || t[51] !== 2 || !twoMomentsPossible(w, fields)) {
 throw Error("Unexpected example data");
}
const cert = [33,39,40,46,51,58,65,71,72,78,83,90,163,170,195,202];
const lhs = new Uint8Array(256);
let rhs = 0;
for (const x of cert) {
 let constant = -fields[x];
 for (const [y, s] of A[x]) if (!w[y]) {
  lhs[y] ^= 1;
  constant += s;
 }
 if (!w[x] && (fields[x] & 1)) lhs[x] ^= 1;
 if (constant % 2) throw Error("Broken parity");
 rhs ^= (constant / 2) & 1;
}
if (lhs.some(x => x) || rhs !== 1) throw Error("Invalid XOR contradiction");
console.log({ witnessRank: fixed.rank, swaps, localPass, additionalRejections, cert });

