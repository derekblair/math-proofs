'use strict';
const assert=require('node:assert/strict');
const catalogue={10:[[208,672,448,896,769,258,517,15,60,90],[336,224,448,896,641,770,519,30,45,120],[240,240,960,960,771,771,15,15,60,60],[240,480,960,896,769,515,7,15,30,60],[720,480,832,896,257,514,7,11,30,45],[208,480,320,896,769,514,519,11,30,120],[336,224,384,960,641,770,11,30,45,56],[368,224,416,960,641,519,11,30,13,56],[208,480,960,640,769,514,7,15,22,60],[208,224,448,896,769,770,519,15,60,120],[80,224,448,768,897,770,519,22,60,120],[80,224,448,832,897,770,15,22,60,56],[112,224,480,832,897,519,15,22,28,56],[96,240,480,832,770,519,15,6,28,56],[720,480,448,640,257,514,7,15,534,297],[592,224,448,768,385,770,7,534,60,169],[624,224,480,832,385,7,15,534,28,137],[616,240,480,385,770,7,7,526,28,145],[616,480,832,385,768,3,7,522,30,149]]};
const f9=[[112,224,448,384,385,259,7,30,60],[112,416,192,192,385,3,269,30,82],[112,224,448,320,385,259,15,22,60],[112,224,448,448,385,259,15,30,60]];
const p=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function components(W,S){
 const plan=[];
 function crawl(start,done){
  if(!start)return done;
  const k=31-Math.clz32(start&-start),b=1<<k,rest=start^b;
  return crawl(rest|(W[k]&S&~(done|b)),done|b);
 }
 for(let R=S;R;){
  const C=crawl(R&-R,0);
  const cost=W.reduce((e,a,i)=>e+(C>>i&1?p(a&C):0),0)/2;
  const n=p(C);
  assert(cost===n-1||cost===n&&n>=4);
  plan.push([n,cost]);R^=C;
 }
 return plan.sort(([a,b],[c,d])=>a-c||b-d);
}
function atlas(f,mode){
 const A=new Map();
 for(const W of catalogue[f]){
  const H=W.reduce((m,w,i)=>m|(p(w)===4?1<<i:0),0);
  function test(S){
   if(W.some((w,i)=>(S>>i&1)&&p(w&S)>2))return;
   const C=components(W,S), key=C.map(x=>x.join(':')).join(',');
   A.set(key,[p(S),C.reduce((s,x)=>s+x[1],0)]);
  }
  if(mode===0){for(let S=H;;S=(S-1)&H){test(S);if(!S)break;}}
  else{
   function choose(R,S){
    if(!R){test(S);return;}
    const bit=R&-R, i=31-Math.clz32(bit),tail=R^bit;
    choose(tail,S);
    if(p(W[i]&S)<=2&&W.every((a,j)=>!(S>>j&1)||!(W[i]>>j&1)||p(a&S)<=1))choose(tail,S|bit);
   }
   choose(H,0);
  }
 }
 return A;
}

const range=n=>Array.from({length:n},(_,i)=>i);
const slots=(W,m)=>range(W.length).filter(i=>m>>i&1);
const high=W=>W.reduce((m,w,i)=>m|(p(w)===4?1<<i:0),0);
const shape=(W,S)=>components(W,S).map(x=>x.join(':')).join(',');
const candidates=atlas(10,0);
assert.equal(candidates.size,18);
assert.deepEqual([...candidates.keys()].sort(), [...atlas(10,1).keys()].sort());
const degNew=2;
const witnessSignatures={};
let highPairs=0;
for(const W of f9){
 const H=high(W), d=W.map(p);
 for(const u of range(W.length)){
  const sig=slots(W,W[u]).map(i=>d[i]).sort().join('');
  (witnessSignatures[d[u]]??=new Set()).add(sig);
  if(d[u]===4)assert.equal(W[u]&H,0);
  for(const v of slots(W,H))if(d[u]===4&&u<v){
   highPairs++;
   const common=slots(W,W[u]&W[v]), lows=common.filter(t=>d[t]===2);
   assert(common.length>=2);
   assert(lows.length<=2);
   if(lows.length===2)assert.equal(common.length,2);
  }
 }
}
assert.equal(highPairs,6);
assert.deepEqual([...witnessSignatures[2]].sort(),['33','44']);
assert.deepEqual([...witnessSignatures[3]].sort(),['234','333','334','344','444']);
assert.deepEqual([...witnessSignatures[4]].sort(),['2233','2333','3333']);

let cycles4=0,cycles5=0;
const cycleParents={4:new Set,5:new Set}, offCounts={4:new Set,5:new Set};
for(const [j,W] of catalogue[10].entries()){
 const H=high(W);
 for(let S=H;S;S=(S-1)&H){
  const k=p(S);
  if((k!==4&&k!==5)||slots(W,S).some(u=>p(W[u]&S)>2)||shape(W,S)!==k+':'+k)continue;
  if(k===4)cycles4++;else cycles5++;
  cycleParents[k].add(j);
  const outside=slots(W,((1<<W.length)-1)^S).filter(i=>!(W[i]&S));
  offCounts[k].add(outside.length);
  if(k===5)assert.equal(outside.length,0);
  else {
   assert(outside.length<=2);
   for(const u of outside)for(const v of outside)assert.equal(W[u]>>v&1,0);
  }
 }
}
assert.deepEqual([...cycleParents[4]],[2,3,13]);
assert.deepEqual([...cycleParents[5]],[2,14]);
assert.equal(cycles4,27);assert.equal(cycles5,33);
assert.deepEqual([...offCounts[4]].sort(),[0,2]);

// Enumerate all ordered subsets of the marked degree-ten chart selected to be S,
// then delete the 0/1/2 marked f9 vertices, respecting AB's actual edge.
const clips=new Map();
for(const W of catalogue[10]){
 const H=high(W);
 for(let S=H;;S=(S-1)&H){
  if(!slots(W,S).some(u=>p(W[u]&S)>degNew)){
   for(let J=S;;J=(J-1)&S){
    const k=p(J);
    if(k<=2){
     const ab=k===2&&slots(W,J).some(u=>W[u]&J)?1:0;
     const key=k+':'+ab;
     if(!clips.has(key))clips.set(key,new Set());
     clips.get(key).add(shape(W,S^J));
    }
    if(!J)break;
   }
  }
  if(!S)break;
 }
}
const table=Object.fromEntries([...clips].sort().map(([k,x])=>[k,[...x].sort()]));
assert.deepEqual(table['0:0'],[...candidates.keys()].sort());
for(const k of ['1:0','2:0','2:1'])assert(!table[k].includes('5:5'));
assert(!table['2:1'].some(s=>s.includes('4:3')||s.includes('4:4')));
assert(!table['2:0'].some(s=>s.includes('4:3')));
assert.deepEqual(table['2:0'].filter(s=>s.includes('4:4')),['4:4']);

// For the actual common witnesses of AB, codegrees are 2/3/4.  Digits 1/2/3
// encode exactly those positive codegrees on the six exceptional pairs.
function abWitnesses(word){
 const t=+word[0]+1;
 if(t===1)return true;
 const known=[];
 for(const [u,v] of [[1,3],[2,4]])if(+word[u]&&+word[v])known.push([+word[u]+1,+word[v]+1]);
 if(known.length===2&&+word[5])return false; // K4
 function fill(pair){
  if(pair.length===t){
   return [0,1].every(i=>witnessSignatures[t].has(pair.map(x=>x[i]).sort().join('')));
  }
  for(const a of [2,3,4])for(const b of [2,3,4])if(a!==4||b!==4)
   if(fill([...pair,[a,b]]))return true;
  return false;
 }
 return fill(known);
}
function allowed(word,s){
 // With any ordinary P or doubly high degree-nine label, CD is a nonedge.
 const a=+(word[1]==='3'&&word[2]==='3');
 const b=+(word[3]==='3'&&word[4]==='3');
 const common=+(word[1]!=='0'&&word[2]!=='0')+(word[3]!=='0'&&word[4]!=='0');
 if(word[5]!=='0'&&(s!==''||a+b))return false;
 // An A/B edge, even if not low, is tracked when both are doubly high.
 const key=(a+b)+':'+(a&&b&&word[0]!=='0'?1:0);
 if(!clips.get(key).has(s))return false;
 if(s.includes('5:5')&&common)return false;
 if(s.includes('4:4')&&common===2&&word[0]!=='0')return false;
 return true;
}
const counts=[0,0,0,0], failure=[];
const words=Array.from({length:4096},(_,i)=>i.toString(4).padStart(6,'0'));
for(const word of words)if(!abWitnesses(word)){counts[0]++;if(+word[0]===1)counts[1]++;if(+word[0]===2)counts[2]++;if(+word[0]===3)counts[3]++;failure.push(word);}
const hhLow=words.filter(w=>w[0]==='1'&&((w[1]==='3'&&w[3]==='3')||(w[2]==='3'&&w[4]==='3')));
assert.deepEqual(hhLow.filter(abWitnesses),['133330']);
assert.equal(abWitnesses('103030'),false);
const shapeTable=[...candidates.keys()].sort(), bins=Object.fromEntries(shapeTable.map(s=>[s,0]));
for(const w of words)if(abWitnesses(w))for(const s of shapeTable)if(allowed(w,s))bins[s]++;
console.log('f9 sorted witness codegree signatures',JSON.stringify(Object.fromEntries(Object.entries(witnessSignatures).map(([k,v])=>[k,[...v].sort()]))));
console.log('unordered f9 high-pair controls',highPairs,'cycles4',cycles4,'cycles5',cycles5);
console.log('exact augmented atlas clips',JSON.stringify(table));
console.log('labelled raw typed AB-edge failures total/low/mid/high',counts.join('/'));
console.log('typed low AB with any shared-high witness:',hhLow.length,'raw, only',hhLow.filter(abWitnesses).join());
console.log('surviving labelled word count by ordinary shape',JSON.stringify(bins));
if(process.argv.length>2){
 const fs=require('node:fs'), input=fs.readFileSync(process.argv.at(-1),'utf8').trim().split(/[\s,]+/);
 assert(input.every(w=>/^[0-3]{6}$/.test(w)));assert.equal(new Set(input).size,input.length);
 function report(L){
  const fail=[], shrink=[], avoid=[];
  for(const w of L){
   if(!abWitnesses(w)){fail.push(w);continue;}
   const shrunk=shapeTable.filter(s=>allowed(w,s));
   const baseline=shapeTable.filter(s=>w[5]==='0'||s==='');
   if(!shrunk.length)fail.push(w);
   else if(shrunk.length<baseline.length)shrink.push([w,baseline.length,shrunk.length]);
   else avoid.push(w);
  }
  return {fail,shrink,avoid};
 }
 const result=report(input);
 console.log('input word full/shape-restricted/untouched',result.fail.length,result.shrink.length,result.avoid.length);
 console.log(JSON.stringify(result));
 if(input.length===112){
  assert.deepEqual(result.fail,['103030','103033','103130','103230']);
  assert.equal(result.shrink.length,43);
  assert.equal(result.avoid.length,65);
  assert.deepEqual(result.shrink.filter(([w])=>['033330','133330','233330'].includes(w)),[['033330',18,10],['133330',18,8],['233330',18,8]]);
 }
}
console.log('PASS exact standalone f9 witness and f10 augmented clipping controls');
console.log('SHAPES '+JSON.stringify(Object.fromEntries(words.map(w=>[w,abWitnesses(w)?shapeTable.filter(s=>allowed(w,s)):[]]))));
