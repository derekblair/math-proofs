'use strict';
const assert=require('node:assert/strict');
const f8=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],[112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],[40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],[56,112,224,193,131,7,14,28]];
const f9=[[112,224,448,384,385,259,7,30,60],[112,416,192,192,385,3,269,30,82],[112,224,448,320,385,259,15,22,60],[112,224,448,448,385,259,15,30,60]];
const f10=[[208,672,448,896,769,258,517,15,60,90],[336,224,448,896,641,770,519,30,45,120],[240,240,960,960,771,771,15,15,60,60],[240,480,960,896,769,515,7,15,30,60],[720,480,832,896,257,514,7,11,30,45],[208,480,320,896,769,514,519,11,30,120],[336,224,384,960,641,770,11,30,45,56],[368,224,416,960,641,519,11,30,13,56],[208,480,960,640,769,514,7,15,22,60],[208,224,448,896,769,770,519,15,60,120],[80,224,448,768,897,770,519,22,60,120],[80,224,448,832,897,770,15,22,60,56],[112,224,480,832,897,519,15,22,28,56],[96,240,480,832,770,519,15,6,28,56],[720,480,448,640,257,514,7,15,534,297],[592,224,448,768,385,770,7,534,60,169],[624,224,480,832,385,7,15,534,28,137],[616,240,480,385,770,7,7,526,28,145],[616,480,832,385,768,3,7,522,30,149]];
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const range=n=>Array.from({length:n},(_,i)=>i);
const bits=(m,n=10)=>range(n).filter(i=>m>>i&1);
const bit=(m,i)=>(m>>i)&1;
const on=(W,i,j)=>bit(W[i],j);
const mask=L=>L.reduce((m,i)=>m|1<<i,0);
const high=W=>mask(range(W.length).filter(i=>pop(W[i])===4));
const low=W=>mask(range(W.length).filter(i=>pop(W[i])===2));
for(const W of [...f8,...f9,...f10]){
 assert(W.every((r,i)=>!bit(r,i)&&pop(r)>=2&&pop(r)<=4&&range(W.length).every(j=>on(W,i,j)===on(W,j,i))));
 assert(W.every((r,i)=>bits(r,W.length).every(j=>!(r&W[j])))); // each link triangle-free
}
for(const W of f8){
 const H=high(W),ls=low(W);
 if(H){
  const [a,b]=bits(H,8);assert.equal(pop(H),2);assert(!on(W,a,b));
  const X=W[a]&W[b];assert.equal(pop(X),2);assert.equal(X&ls,X);
  for(const i of bits(255&~(H|X),8))assert.equal(pop(W[i]&H),1);
 }
 for(const i of bits(ls,8)){
  assert(pop(W[i]&ls)<=1);
  for(const j of bits(ls,8))if(i<j&&W[i]===W[j])assert.equal(W[i],H);
 }
}
let twin9=0;
for(const W of f9){
 const H=high(W),ls=low(W);
 assert(bits(H,9).every(i=>!(W[i]&H)));
 for(const i of bits(ls,9))for(const j of bits(ls,9))if(i<j&&W[i]===W[j]){
  twin9++;assert.equal(W[i],H);assert.equal(pop(H),2);
 }
}
assert.equal(twin9,1);
function sub(H,mode){
 if(mode===0){
  const out=[];for(let S=H;;S=(S-1)&H){out.push(S);if(!S)return out;}
 }
 return bits(H).reduce((L,i)=>L.concat(L.map(S=>S|(1<<i))),[0]);
}
function comps(W,S){
 const out=[];
 for(const i of bits(S)){
  if(out.some(c=>bit(c,i)))continue;
  const L=[i];
  for(let t=0;t<L.length;t++)for(const j of bits(W[L[t]]&S))if(!L.includes(j))L.push(j);
  out.push(mask(L));
 }
 return out;
}
function shape(W,S){
 const L=bits(S);
 if(L.some(i=>pop(W[i]&S)>2))return null;
 return comps(W,S).map(m=>[pop(m),bits(m).reduce((s,i)=>s+pop(W[i]&m),0)/2].join(':')).sort().join(',');
}
function scan(mode){
 const ans={shapes:new Set(),P4:new Set(),C5:new Set(),rows:Array(19).fill(0),distinct:0};
 for(const [z,W] of f10.entries())for(const S of sub(high(W),mode)){
  const key=shape(W,S);
  if(key===null)continue;
  ans.shapes.add(key);
  if(key==='5:5'){
   const L=bits(S), rem=bits(1023^S);
   const order=[L[0],bits(W[L[0]]&S)[0]];
   while(order.length<5)order.push(bits(W[order.at(-1)]&S).find(j=>j!==order.at(-2)));
   assert.equal(new Set(order).size,5);assert(on(W,order[4],order[0]));
   const normalized=range(5).map(k=>rem.filter(a=>(W[a]&S)===mask([order[(k+4)%5],order[(k+1)%5]])));
   assert(normalized.every(xs=>xs.length===1));
   assert.equal(new Set(normalized.flat()).size,5);
   ans.C5.add(z+':'+S);
  }
  if(key!=='4:3')continue;
  const ends=bits(S).filter(i=>pop(W[i]&S)===1),[x,y]=ends, mid=S^mask(ends);
  let pairs=[];
  if(mode===0){
   for(const a of bits(W[x]&~S&1023))
    for(const b of bits(W[y]&~S&1023))
     if(!((W[a]|W[b])&mid)&&(a===b||(!on(W,a,y)&&!on(W,b,x))))pairs.push([a,b]);
  }else{
   for(const a of range(10))for(const b of range(10)){
    if(bit(S,a)||bit(S,b))continue;
    const aa=W[a]&S, bb=W[b]&S;
    if(a===b?(aa===mask([x,y])):(aa===(1<<x)&&bb===(1<<y)))pairs.push([a,b]);
   }
  }
  for(const [a,b] of pairs){ans.P4.add([z,S,a,b].join(':'));ans.rows[z]++;if(a!==b)ans.distinct++;}
 }
 return {shapes:[...ans.shapes].sort(),P4:[...ans.P4].sort(),C5:[...ans.C5].sort(),rows:ans.rows,distinct:ans.distinct};
}
const a=scan(0),b=scan(1);assert.deepEqual(a,b);
const group={};
for(const s of a.shapes){
 const d=s===''?0:s.split(',').reduce((n,v)=>n+Number(v.split(':')[1]),0);
 (group[d]??=[]).push(s);
}
assert.deepEqual(group[3],['1:0,4:3','4:3']);
assert.deepEqual(group[4],['1:0,1:0,4:4','1:0,4:4','4:4']);
assert.deepEqual(group[5],['5:5']);
assert.equal(a.shapes.length,18);
assert.equal(a.C5.length,33);assert.equal(a.P4.length,182);assert.equal(a.distinct,0);
console.log('literal reciprocal shapes/d3,d4,d5',a.shapes.length,JSON.stringify([group[3],group[4],group[5]]));
console.log('induced high C5 normalized exact odd auxiliary pair footprints',a.C5.length);
console.log('induced high P4 possible ordered endpoint exits / distinct exits',a.P4.length,a.distinct,'major row counts',JSON.stringify(a.rows.filter(Boolean)));
console.log('degree-nine low-twin pair rows',twin9);

// Boundary tape: triangle avoiding choices at each endpoint.  This is the
// restricted alternating path construction, not a claim about all extensions.
const mono=(a,b,c)=>a===b&&b===c;
let controls=0;
for(const n of [1,2,3,4,5,6])for(let pattern=0;pattern<16;pattern++){
 const [a,b,c,d]=range(4).map(i=>bit(pattern,i));
 const allowed=[0,1].filter(t=>{
  const u=t^(n&1);
  return [0,1].some(k=>!mono(t,a,k)&&!mono(1-t,b,k))&&[0,1].some(k=>!mono(u,c,k)&&!mono(1-u,d,k));
 });
 assert.equal(allowed.length===0,a!==b&&c!==d&&(a^c)===(1^(n&1)));
 controls++;
}
assert.equal(controls,96);
console.log('restricted path parity controls',controls);
console.log('PASS reciprocal cycle and three-edge exit controls');
