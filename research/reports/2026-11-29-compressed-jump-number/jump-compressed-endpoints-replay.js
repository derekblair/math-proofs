function endpoints(pred){
const n=pred.length,m=1<<n;
const lo=new Int8Array(m*n).fill(100),hi=new Int8Array(m*n).fill(-1);
for(let i=0;i<n;i++)if(!pred[i])lo[(1<<i)*n+i]=hi[(1<<i)*n+i]=0;
for(let mask=1;mask<m-1;mask++){
  for(let j=0;j<n;j++)if(!(mask&(1<<j))&&!(pred[j]&~mask)){
    const k=(mask|(1<<j))*n+j;
    for(let i=0;i<n;i++)if(hi[mask*n+i]>=0){
      const d=Number(!(pred[j]&(1<<i)));
      lo[k]=Math.min(lo[k],lo[mask*n+i]+d);hi[k]=Math.max(hi[k],hi[mask*n+i]+d);
    }
  }
}
function decode(D,choose,sentinel){
  const order=[];let mask=m-1,last=-1,num=sentinel;
  for(let i=0;i<n;i++)if(choose(D[mask*n+i],num)){last=i;num=D[mask*n+i];}
  while(mask){
    order.push(last);mask^=1<<last;if(!mask)break;
    for(let i=0;i<n;i++)if((mask&(1<<i))&&D[mask*n+i]+Number(!(pred[last]&(1<<i)))===num){
      last=i;num=D[mask*n+i];break;
    }
  }
  return [order.reverse(),order.slice(1).reduce((s,j,i)=>s+Number(!(pred[j]&(1<<order[i]))),0)];
}
return [decode(lo,(a,b)=>a<b,100),decode(hi,(a,b)=>a>b,-1)];
}

function exactCompressedBounds(pred,lengths){
  const q=pred.length,full=(1<<q)-1;
  const adjacent=pred.map((incoming,i)=>{
    let mask=0;
    for(let j=0;j<q;j++){
      if(i!==j&&!(incoming&(1<<j))&&!(pred[j]&(1<<i)))mask|=1<<j;
    }
    return mask;
  });
  const total=lengths.reduce((a,b)=>a+b,0n);
  let paths=1n;
  for(let active=1;active<=full;active++){
    let score=0n;
    for(let i=0;i<q;i++)if(!(active&(1<<i)))score-=lengths[i];
    let unvisited=active;
    while(unvisited){
      let frontier=unvisited&-unvisited;
      let i=31-Math.clz32(frontier);
      unvisited^=frontier;
      if(!(adjacent[i]&active)){
        score+=lengths[i];
        continue;
      }
      score+=1n;
      while(frontier){
        const bit=frontier&-frontier;
        frontier^=bit;
        i=31-Math.clz32(bit);
        const newlySeen=adjacent[i]&unvisited;
        unvisited^=newlySeen;
        frontier|=newlySeen;
      }
    }
    if(score>paths)paths=score;
  }
  return [BigInt(endpoints(pred)[0][1]),total-paths];
}

function inflate(pred,lengths){
  const blocks=[];
  const expanded=[];
  for(let i=0;i<pred.length;i++){
    let before=0,own=0;
    for(let j=0;j<i;j++)if(pred[i]&(1<<j))before|=blocks[j];
    for(let k=0;k<Number(lengths[i]);k++){
      const bit=1<<expanded.length;
      expanded.push(before|own);
      own|=bit;
    }
    blocks.push(own);
  }
  return expanded;
}


let seed=522319;
function random(max){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%max}
for(let sample=0;sample<4500;sample++){
  const q=1+random(8),pred=Array(q).fill(0),density=random(101);
  for(let j=0;j<q;j++)for(let i=0;i<j;i++)if(random(100)<density)pred[j]|=(1<<i)|pred[i];
  let budget=13-q;
  const lengths=pred.map(()=>{
    const more=random(Math.min(3,budget)+1);
    budget-=more;
    return 1n+BigInt(more);
  });
  const a=exactCompressedBounds(pred,lengths),b=endpoints(inflate(pred,lengths)).map(x=>BigInt(x[1]));
  if(a[0]!==b[0]||a[1]!==b[1])throw Error(JSON.stringify({sample,pred}));
}
const huge=10n**100n;
const two=exactCompressedBounds([0,0],[huge,67n]);
const three=exactCompressedBounds([0,0,0],[huge,huge,huge]);
const chain=exactCompressedBounds([0,1,3],[huge,huge,huge]);
if(two[0]!==1n||two[1]!==134n||three[0]!==2n||three[1]!==3n*huge-1n||chain[0]!==0n||chain[1]!==0n)throw Error("100-digit replay");
console.log("4,500 expanded baselines and three 100-digit fixtures passed");
