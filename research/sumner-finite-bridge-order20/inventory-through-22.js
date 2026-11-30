"use strict";

function multisetCount(types, amount) {
  let answer=1n;
  for(let j=1;j<=amount;j++) answer=answer*(types+BigInt(j)-1n)/BigInt(j);
  return answer;
}

function emptyForests(size) {
  return Array.from({length:size+1},()=>Array.from({length:size+1},()=>[0n,0n]));
}

// A single orientation of child edges. The three indices record total size,
// child count, and whether at least one child is a literal leaf.
function countForests(branch, size) {
  let table=emptyForests(size);
  table[0][0][0]=1n;
  for(let order=1;order<=size;order++) {
    const next=emptyForests(size);
    const choices=Array.from({length:Math.floor(size/order)+1},(_,j)=>multisetCount(branch[order][0],j));
    for(let total=0;total<=size;total++)for(let count=0;count<=total;count++)
      for(let leaf=0;leaf<2;leaf++) {
        const before=table[total][count][leaf];
        if(before===0n) continue;
        for(let j=0;total+j*order<=size;j++) {
          const afterLeaf=leaf||+(order===1&&j>0);
          next[total+j*order][count+j][afterLeaf]+=before*choices[j];
        }
      }
    table=next;
  }
  return table.map(level=>level.flatMap((count,c)=>count.flatMap((ways,leaf)=>ways>0n?[{count:c,leaf,ways}]:[])));
}

function fits(incoming,outgoing,gate,parent=0,parentLeaf=0) {
  const inCount=incoming.count;
  const outCount=outgoing.count+parent;
  return (!incoming.leaf||outCount<=gate) &&
         (!(outgoing.leaf||parentLeaf)||inCount<=gate);
}

function countThrough(gate,limit) {
  // By reversal one parent-edge orientation suffices. The entries count
  // branches with an outside parent that is nonleaf or leaf respectively.
  const branch=[null,[1n,1n]];
  const results=[null,{rooted:1n,edge:0n,unrooted:1n,selfDual:1n,classes:1n}];
  for(let n=2;n<=limit;n++) {
    const forest=countForests(branch,n-1);
    const parentWays=[0n,0n];
    let rooted=2n*branch[n-1][1];
    for(let size=0;size<n;size++)
      for(const incoming of forest[size])for(const outgoing of forest[n-1-size]) {
        const ways=incoming.ways*outgoing.ways;
        if(incoming.count+outgoing.count>=2 && fits(incoming,outgoing,gate))
          rooted+=ways;
        for(let parentLeaf=0;parentLeaf<2;parentLeaf++)
          if(fits(incoming,outgoing,gate,1,parentLeaf))parentWays[parentLeaf]+=ways;
      }
    branch[n]=parentWays;
    let edge=0n;
    for(let j=1;j<n;j++)edge+=branch[j][+(n-j===1)]*branch[n-j][+(j===1)];
    let selfDual=0n;
    if(n%2===0)selfDual=branch[n/2][+(n===2)];
    else for(const half of forest[(n-1)/2])
      if(fits(half,half,gate))selfDual+=half.ways;
    const unrooted=rooted-edge;
    if(unrooted<selfDual||(unrooted+selfDual)%2n!==0n)throw Error("orbit parity");
    results[n]={rooted,edge,unrooted,selfDual,classes:(unrooted+selfDual)/2n};
  }
  return results;
}

function bruteCount(limit) {
  const words=[null,["()"]], result=[null,[1]];
  for(let n=2;n<=limit;n++) {
    const types=[];
    for(let size=1;size<n;size++)for(const word of words[size])
      for(const sign of ["+","-"])types.push({size,code:sign+word});
    const rooted=[];
    function choose(left,start,parts){
      if(left===0){rooted.push("("+parts.slice().sort().join("")+")");return;}
      for(let i=start;i<types.length && types[i].size<=left;i++){
        parts.push(types[i].code);
        choose(left-types[i].size,i,parts);
        parts.pop();
      }
    }
    choose(n-1,0,[]);
    if(new Set(rooted).size!==rooted.length)throw Error("duplicate rooted word");
    words[n]=rooted;
    const census=new Map();
    for(const word of rooted) {
      const adjacency=[];
      let pos=0;
      function parse(parent,sign) {
        if(word[pos++]!=="(")throw Error("bad opening");
        const v=adjacency.length;adjacency.push([]);
        if(parent!==-1) {
          adjacency[parent].push([v,sign]);
          adjacency[v].push([parent,-sign]);
        }
        while(word[pos]==="+"||word[pos]==="-")parse(v,word[pos++]==="+"?1:-1);
        if(word[pos++]!==")")throw Error("bad closing");
      }
      parse(-1,0);
      function write(v,parent,reverse) {
        return "("+adjacency[v].filter(([w])=>w!==parent)
          .map(([w,e])=>(e*reverse===1?"+":"-")+write(w,v,reverse)).sort().join("")+")";
      }
      const key=adjacency.flatMap((_,v)=>[write(v,-1,1),write(v,-1,-1)]).sort()[0];
      const degree=Math.max(0,...adjacency.flatMap(edges=>edges
        .filter(([w])=>adjacency[w].length===1)
        .map(([,e])=>edges.filter(([,f])=>e!==f).length)));
      if(census.has(key)&&census.get(key)!==degree)throw Error("degree invariance");
      census.set(key,degree);
    }
    result[n]=Array(n).fill(0);
    for(const degree of census.values()) result[n][degree]++;
  }
  return result;
}

function verifyAndCount(limit) {
  const byGate=Array.from({length:limit},(_,gate)=>countThrough(gate,limit));
  const total=byGate[limit-1];
  const brute=bruteCount(8);
  for(let n=1;n<=8;n++) {
    let subtotal=0;
    for(let d=0;d<n;d++) {
      subtotal+=brute[n][d]??0;
      if(BigInt(subtotal)!==byGate[d][n].classes)throw Error("literal mismatch "+n+"/"+d);
    }
  }
  const anchors=[
    [14,132856766n,10598452n,2058n],
    [15,676398395n,50235931n,3177n],
    [16,3466799104n,240872654n,9498n],
    [17,17873508798n,1166732814n,14830n],
    [18,92630098886n,5702001435n,44947n],
  ];
  for(const [n,rooted,unrooted,selfDual] of anchors)
    if(n<=limit&&(total[n].rooted!==rooted||total[n].unrooted!==unrooted||total[n].selfDual!==selfDual))
      throw Error("published inventory mismatch "+n);
  const expected14=[66111n,1775627n,4096333n,5030874n,5300255n];
  for(let d=0;d<4;d++)
    if(byGate[d][14].classes!==expected14[d])throw Error("order-14 sector mismatch");
  if(total[14].classes!==expected14[4])throw Error("order-14 total mismatch");
  const rows=[];
  for(let n=14;n<=limit;n++) {
    const cumulative=byGate.slice(0,n-1).map(series=>series[n].classes);
    const exact=cumulative.map((current,d)=>current-(cumulative[d-1]??0n));
    if(cumulative.at(-1)!==total[n].classes||exact.some(x=>x<0n))throw Error("sector tally");
    rows.push({n,...total[n],exact});
  }
  return rows;
}

const rows=verifyAndCount(22);
console.log(JSON.stringify(rows,(_,value)=>typeof value==="bigint"?String(value):value,2));
