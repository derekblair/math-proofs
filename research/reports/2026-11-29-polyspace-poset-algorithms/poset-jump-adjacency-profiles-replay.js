"use strict";

function replay() {
  function closure(rows) {
    const result=rows.slice();
    for(let k=0;k<rows.length;k++) {
      for(let i=0;i<rows.length;i++) if(result[i] & (1<<k)) result[i]|=result[k];
    }
    return result;
  }

  function visitOrders(order, consume) {
    const n=order.length, full=(1<<n)-1;
    const pred=Array(n).fill(0);
    for(let i=0;i<n;i++) {
      for(let j=0;j<n;j++) if(order[i] & (1<<j)) pred[j]|=1<<i;
    }
    const word=[];
    function visit(mask,jumps) {
      if(mask===full) {
        consume(word,jumps);
        return;
      }
      for(let x=0;x<n;x++) {
        const bit=1<<x;
        if((mask & bit) || (pred[x] & mask)!==pred[x]) continue;
        const prev=word.at(-1);
        word.push(x);
        visit(mask|bit,jumps+Number(prev!==undefined && !(order[prev] & bit)));
        word.pop();
      }
    }
    visit(0,0);
  }

  function hist(order,first) {
    const h=Array(order.length+1).fill(0n);
    visitOrders(order,(word,jumps)=>{ if(first===undefined || word[0]===first) h[jumps]++; });
    return h;
  }

  function plus(a,b,sign=1n) {
    return a.map((v,i)=>v+sign*b[i]);
  }

  function recoverOnce(f) {
    const p=Array(f.length).fill(0n);
    for(let i=0;i<f.length-1;i++) p[i+1]=p[i]+f[i];
    if(p.at(-1)+f.at(-1)!==0n) throw Error("unexpected top coefficient");
    return p;
  }

  function bitCount(mask) {
    let count=0;
    while(mask) {
      mask&=mask-1;
      count++;
    }
    return count;
  }

  function check(rows, edges, first) {
    const n=rows.length, all=(1<<edges.length)-1;
    const reference=Array.from({length:all+1},()=>Array(n+1).fill(0n));
    const contains=Array(reference.length);
    const f=Array(reference.length);
    visitOrders(rows,(word,j) => {
      if(first!==undefined && word[0]!==first) return;
      const ranks=Array(n);
      word.forEach((x,i)=>ranks[x]=i);
      let mask=0;
      edges.forEach(([x,y],i)=>{
        if(Math.abs(ranks[x]-ranks[y])===1) mask|=1<<i;
      });
      reference[mask][j]++;
    });
    let calls=0;
    for(let subset=0;subset<=all;subset++) {
      const h=Array(n+1).fill(0n);
      for(let orientation=subset; ;orientation=(orientation-1)&subset) {
        const Q=rows.slice();
        edges.forEach(([x,y],i)=>{
          const bit=1<<i;
          if(!(subset&bit)) return;
          if(orientation&bit) Q[x]|=1<<y;
          else Q[y]|=1<<x;
        });
        const R=closure(Q);
        if(R.every((r,i)=>!(r&(1<<i)))){
          const q=hist(R,first);
          q.forEach((v,i)=>h[i]+=v);
        }
        calls++;
        if(!orientation) break;
      }
      f[subset]=h;
      let t=Array(n+1).fill(0n);
      for(let sub=subset; ;sub=(sub-1)&subset) {
        t=plus(t,f[sub],bitCount(subset^sub)%2?-1n:1n);
        if(!sub) break;
      }
      for(let i=0;i<bitCount(subset);i++) t=recoverOnce(t);
      contains[subset]=t;
    }
    for(let subset=0;subset<=all;subset++) {
      let r=Array(n+1).fill(0n);
      for(let sup=subset;sup<=all;sup++) {
        if((subset&sup)!==subset) continue;
        r=plus(r,contains[sup],bitCount(sup^subset)%2?-1n:1n);
      }
      if(r.some((v,i)=>v!==reference[subset][i])) throw Error("wrong exact pattern");
    }
    return calls;
  }

  let seed=28917;
  function random(n) {
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    return (seed>>>8)%n;
  }
  let fixtures=0,calls=0,patterns=0,allPairs=0;
  function exercise(r,larger=false) {
    const n=r.length, p=closure(r);
    const edges=[];
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) if(!(p[i]&(1<<j))) edges.push([i,j]);
    for(let j=edges.length-1;j>0;j--) {
      const k=random(j+1);
      [edges[j],edges[k]]=[edges[k],edges[j]];
    }
    edges.length=Math.min(edges.length,larger?4:3);
    if(edges.length) allPairs++;
    calls+=check(p,edges);
    patterns+=1<<edges.length;
    fixtures++;
  }
  for(let n=1;n<=5;n++){
    const candidates=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)candidates.push([i,j]);
    for(let mask=0;mask<(1<<candidates.length);mask++){
      const r=Array(n).fill(0);
      candidates.forEach(([x,y],i)=>{if(mask&(1<<i))r[x]|=1<<y;});
      exercise(r);
    }
  }
  for(let n=6;n<=8;n++)for(let trial=0;trial<33;trial++) {
    const r=Array(n).fill(0);
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(random(5)<2)r[i]|=1<<j;
    exercise(r,true);
  }

  let conditionedChecks=0;
  for(let n=3;n<=7;n++)for(let trial=0;trial<16;trial++) {
    const r=Array(n).fill(0);
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(random(3)===0)r[i]|=1<<j;
    const p=closure(r), edges=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(p[i]&(1<<j)))edges.push([i,j]);
    for(let first=0;first<n;first++) {
      calls+=check(p,edges.slice(0,3),first);
      conditionedChecks++;
    }
  }
  return {fixtures,fixturesWithIncomparabilities:allPairs,orientationCalls:calls,patternHistograms:patterns,conditionedChecks};
}

console.log(replay());
