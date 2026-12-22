"use strict";
// Independent exact endpoint-plus-flux set check of the five-label gaps.
const alternatives = [];
function words(acc, k) {
  if (acc.length === k) { alternatives.push(acc); return; }
  for (let a=0; a<5; ++a) words([...acc,a],k);
}
words([],2); words([],3);
const memo = new Map();
function relation(word) {
  const key = word.join("");
  if (memo.has(key)) return memo.get(key);
  let states = new Set([256]); // incoming edge value 1, no accumulated flux
  for (const mark of word) {
    const next = new Set();
    for (const e of states) {
      const flux=e&255, cur=e>>8;
      for (let col=1;col<=3;++col) {
        if(col===cur)continue;
        const add=mark===4?0:(cur^col)<<(2*mark);
        next.add(256*col+(flux^add));
      }
    }
    states=next;
  }
  memo.set(key,states);
  return states;
}
const replacements=alternatives.map(w=>[w,relation(w)]);
const counts=Array(9).fill(0), examples=Array(9).fill(null);
function hammingOne(a,b){const d=a^b;return d!==0&&(d&(d-1))===0;}
function audit(word,trace,maxLabel) {
  const l=word.length;
  counts[l]++;
  examples[l]=word;
  if(l===8)return;
  for(let a=0;a<=Math.min(4,maxLabel+1);a++){
    const next=trace.at(-1)^(1<<a);
    if(trace.includes(next)||trace.slice(0,-1).some(x=>hammingOne(x,next)))continue;
    const candidate=[...word,a];
    let shortened=false;
    for(let len=3;len<=candidate.length;len++){
      const r=relation(candidate.slice(-len));
      if(replacements.some(([w,q])=>w.length<len && q.size<=r.size && [...q].every(t=>r.has(t)))){
        shortened=true;break;
      }
    }
    if(!shortened)audit(candidate,[...trace,next],Math.max(a,maxLabel));
  }
}
audit([],[0],-1);
if(counts.join(",")!=="1,1,1,1,1,2,3,3,0")throw Error("unexpected closure");
console.log("canonical counts by length "+counts.join(","));
console.log("one surviving length-seven word "+examples[7].join(","));
console.log("finite kernel order "+(2*(18+128+7*145)+2));
