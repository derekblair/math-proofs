// Node.js. Verify the exact comparison scores for the two template laws and correlation box.

const score=([a,b,c,d])=>Math.max(2*a+b,a+2*b,2*c+d,c+2*d);
function uniformChecks() {
  const permutations=a=>a.length?a.flatMap((x,i)=>permutations(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
  const bins=[0,0,0,0];
  for(const p of permutations([0,1,2,3])){const x=p.indexOf(0)<p.indexOf(1),y=p.indexOf(2)<p.indexOf(3);bins[(x?0:2)+(y?0:1)]++;}
  if(bins.join()!=="6,6,6,6"||score(bins)!==18)throw Error("uniform orders");
  const slots=[0,0,0,0];
  for(let i=0;i<7;i++)slots[(i<4?0:2)+(i<2?0:1)]++;
  if(slots.join()!=="2,2,0,3"||score(slots)!==6)throw Error("insertor score");
  let best=Infinity;
  for(let i=1;i<7;i++)for(let j=1;j<7;j++)if(i!==j){
    const f=[0,0,0,0];
    for(let k=0;k<7;k++)f[(k<i?0:2)+(k<j?0:1)]++;
    best=Math.min(best,score(f));
  }
  if(best!==6)throw Error("unexpected optimum");
  return {uniformOrderCounts:bins,slotCounts:slots,bestInsertorNumerator:best};
}
function sheppChecks() {
  let tests=0,maxNumerator=0, worst=null;
  const total=40000;
  for(let p=21800;p<=22200;p++)for(let q=13800;q<=14200;q++){
    const largest=Math.min(p,q);
    const smallest=Math.max(0,p+q-total,Math.ceil(p*q/total));
    if(smallest>largest)throw Error("empty contingency interval");
    for(const a of [smallest,largest]){
      const counts=[a,p-a,q-a,total-p-q+a];
      const v=score(counts);
      if(v>maxNumerator){maxNumerator=v;worst=counts;}
      if(v*25>23*total)throw Error("Gold bound");
      tests++;
    }
  }
  if(maxNumerator!==36741)throw Error("incorrect worst score");
  return {tests,total,maxNumerator,worst};
}

console.log(JSON.stringify({uniform:uniformChecks(),correlation:sheppChecks()}));
