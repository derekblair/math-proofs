#!/usr/bin/env node
"use strict";

// Exact finite control: max length avoiding a 3/6 block balanced in base
// plus three other rows is 13. A type is a base-3 3-vector; input
// multiplicities are at most two since three copies already form a block.
const types = Array.from({length:27},(_,i)=>i);
const digits = types.map(x=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)]);
const word = {};
for(const d of [1,2]){
  word[d]=[];
  function visit(w,h) {
    if(w.length===3*d){word[d].push(w);return;}
    for(let u=0;u<3;u++) if(h[u]<d){h[u]++;visit([...w,u],h);h[u]--;}
  }
  visit([],[0,0,0]);
}
// A 3-bit slot per (row,hue); no carry for a length <=6.
const enc=digits.map(v=>[0,1,2].map(c=>v.reduce((s,a,j)=>s+2**(9*j+3*((c+3-a)%3)),0)));
function balanced(b){
  const d=b.length/3, target=d*73*(1+512+512**2), t=b.map(x=>enc[x]);
  for(const w of word[d]){
    let s=0;
    for(let j=0;j<b.length;j++) s+=t[j][w[j]];
    if(s===target)return true;
  }
  return false;
}
function pop(x){let k=0;while(x){x &= x-1;k++;}return k;}
function mask(v){return v.reduce((m,x)=>m|(1<<x),0);}
function insist(h){if(!h) throw Error("certificate mismatch");}
const shift=digits.map(a=>digits.map(x=>x.reduce(
  (s,y,j)=>s+3**j*((y-a[j]+3)%3),0)));
const banned = new Set(), known3 = new Set();
function combinations(v,k,fn){
  const q=[];
  function visit(i) {
    if(q.length===k){fn(q);return;}
    for(;i<=v.length-(k-q.length);i++){q.push(v[i]);visit(i+1);q.pop();}
  }
  visit(0);
}
combinations(types,3,b=>{if(balanced(b)){let m=mask(b);known3.add(m);banned.add(m);}});
let distinctSix=0, lineFreeSix=0, balancedLineFreeSix=0;
combinations(types,6,b=>{
  for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<6;k++)
    if(known3.has((1<<b[i])|(1<<b[j])|(1<<b[k])))return;
  lineFreeSix++;
  if(balanced(b)){banned.add(mask(b));balancedLineFreeSix++;}
});
distinctSix=27*26*25*24*23*22/720;
insist(known3.size===63 && distinctSix===296010 &&
       lineFreeSix===182034 && balancedLineFreeSix===6858);
function canAdd(sel,x){
 let y=1<<x;
 function visit(i,k,m){
  if(k===0)return banned.has(m);
  for(;i<=sel.length-k;i++)if(visit(i+1,k-1,m|(1<<sel[i])))return true;
  return false;
 }
 return !visit(0,2,y)&&!visit(0,5,y);
}
const canonical=[...Array(11)].map(()=>[]), count=Array(11).fill(0);
function dfs(sel,start,m){
 const k=sel.length;
 count[k]++;
 if(k>=5 && sel.every(a=>mask(sel.map(x=>shift[a][x]))>=m))
   canonical[k].push([...sel]);
 if(k===10)return;
 for(let x=start;x<27;x++)if(canAdd(sel,x)){
  sel.push(x);dfs(sel,x+1,m|(1<<x));sel.pop();
 }
}
dfs([0],1,1);
insist(JSON.stringify(count.slice(1))===JSON.stringify([1,26,318,2376,11835,38928,70476,45648,4194,0]));
insist(JSON.stringify(canonical.slice(7,10).map(a=>a.length))===JSON.stringify([10068,5706,474]));
console.log({bannedTriples:known3.size,distinctSix,lineFreeSix,balancedLineFreeSix,
             anchored:count.slice(1),canonical789:canonical.slice(7,10).map(a=>a.length)});

const cache = new Map();
function canBalance(columns) {
  const length = columns.length;
  const goal = length / 3;
  const key = columns.join(",");
  if (cache.has(key)) return cache.get(key);
  const counts = Array.from({length:4},()=>[0,0,0]);
  function search(index) {
    if (index === length) return true;
    const labels = [0,...digits[columns[index]]];
    for (let mark = 0; mark < (index === 0 ? 1 : 3); mark++) {
      const hues = labels.map(label => (mark + 3 - label) % 3);
      if (hues.some((hue,row) => counts[row][hue] === goal)) continue;
      hues.forEach((hue,row) => counts[row][hue]++);
      if (search(index + 1)) return true;
      hues.forEach((hue,row) => counts[row][hue]--);
    }
    return false;
  }
  const result = search(0);
  cache.set(key,result);
  return result;
}

function removeBlock(support, weights, size, needsDuplicate) {
  const block = [];
  function select(index, remaining, hasDuplicate) {
    if (remaining === 0) return (!needsDuplicate || hasDuplicate) && canBalance(block);
    if (index === support.length || remaining > 2 * (support.length - index)) return false;
    for (let take = Math.min(weights[index],remaining); take >= 0; take--) {
      for (let j = 0; j < take; j++) block.push(support[index]);
      if (select(index + 1,remaining - take,hasDuplicate || take === 2)) return true;
      block.length -= take;
    }
    return false;
  }
  return select(0,size,false);
}

function census(length) {
  let total = 0;
  const removals = {6:0,9:0,12:0};
  const survivors = [];
  for (let count = Math.ceil(length/2); count <= Math.min(9,length); count++) {
    for (const support of canonical[count]) {
      for (let doubled = 0; doubled < (1<<count); doubled++) {
        if (pop(doubled) !== length - count) continue;
        total++;
        const weights = support.map((_,i) => 1 + ((doubled>>i)&1));
        if (removeBlock(support,weights,6,true)) removals[6]++;
        else if (removeBlock(support,weights,9,false)) removals[9]++;
        else if (length >= 12 && removeBlock(support,weights,12,false)) removals[12]++;
        else survivors.push([support,weights]);
      }
    }
  }
  return {length,total,removals,survivors};
}
for (const length of [12,11]) {
  const result = census(length);
  if (length === 12 && (result.total !== 657164 || result.removals[6] !== 656754 || result.removals[9] !== 404 || result.removals[12] !== 6 || result.survivors.length !== 0)) throw Error("length 12");
  if (length === 11 && (result.total !== 727980 || result.removals[6] !== 719274 || result.removals[9] !== 8634 || result.survivors.length !== 72)) throw Error("length 11");
  if (length === 11) checkThirtyThree(result.survivors);
  console.log({length,total:result.total,removals:result.removals,survivors:result.survivors.length});
}

function checkThirtyThree(profiles) {
  const rotate = (histogram, shift) => histogram.map((_,i) => histogram[(i + 3 - shift) % 3]);
  const compositions = [];
  for (let a = 0; a <= 11; a++) {
    for (let b = 0; a + b <= 11; b++) compositions.push([a,b,11-a-b]);
  }
  let tableCount = 0;
  for (const first of compositions) for (const second of compositions) {
    const third = first.map((a,i) => 11-a-second[i]);
    if (third.some(a => a < 0)) continue;
    if (first.some((a,i) => a + second[(i+1)%3] + third[(i+2)%3] !== 11)) continue;
    if (second.join(",") !== rotate(first,2).join(",") || third.join(",") !== rotate(first,1).join(",")) throw Error("rotation");
    tableCount++;
  }
  if (tableCount !== 78) throw Error("table count");

  function differences([support, weights], shifts) {
    const histograms = [];
    const digit = (type,row) => row === 0 ? 0 : digits[type][row-1];
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) {
      const histogram = [0,0,0];
      support.forEach((type,k) => {
        histogram[(digit(type,j) - digit(type,i) + shifts[j] - shifts[i] + 6)%3] += weights[k];
      });
      histograms.push(histogram);
    }
    return histograms;
  }

  const byAnchor = new Map();
  for (const profile of profiles) for (const shifts of digits) {
    const histograms = differences(profile,[0,...shifts]);
    const key = histograms.slice(0,3).join(",");
    if (!byAnchor.has(key)) byAnchor.set(key,[]);
    byAnchor.get(key).push(histograms.slice(3).flat());
  }
  let trials = 0;
  let compatible = 0;
  for (const profile of profiles) {
    const histograms = differences(profile,[0,0,0,0]);
    const first = histograms.slice(3).flat();
    const candidates = [2,1].map(shift => {
      const key = histograms.slice(0,3).map(h => rotate(h,shift)).join(",");
      return byAnchor.get(key) ?? [];
    });
    for (const second of candidates[0]) for (const third of candidates[1]) {
      trials++;
      if (first.every((a,i) => a + second[i] + third[i] === 11)) compatible++;
    }
  }
  if (trials !== 3840 || compatible !== 0) throw Error("five-row compatibility");
  console.log({tableCount,trials,compatible});
}
