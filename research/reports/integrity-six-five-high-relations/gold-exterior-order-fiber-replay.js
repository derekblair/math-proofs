// Node.js literal replay for the exterior-order certificate.

const pred=[0,1,3,0,0,1,19,119,15,255,319,127,255,511,6143];
const f=[1,4],s=[1,3],core=5;
function verify() {
 const active=[];
 for(let i=core;i<pred.length;i++)if((pred[i]&31)!==31)active.push(i);
 const activeSet=new Set(active);
 const words=[];
 function visit(word){
  words.push(word);
  for(const j of active)if(!word.includes(j)&&active.every(i=>!(pred[j]>>i&1)||word.includes(i)))visit([...word,j]);
 }
 visit([]);
 let paths=0,maxScore=0,maxTotal=1,unique=new Set();
 for(const word of words){
  const labels=[...Array.from({length:core},(_,i)=>i),...word];
  const counts=[0,0,0,0], order=[];
  const rec=(mask,k)=>{
    if(order.length===labels.length){
      const code=2*(order.indexOf(f[0])>order.indexOf(f[1]))+(order.indexOf(s[0])>order.indexOf(s[1]));
      counts[code]++;return;
    }
    for(const j of labels)if(!(mask>>j&1)&&!labels.some(i=>(pred[j]>>i&1)&&!(mask>>i&1))){
      if(activeSet.has(j)&&word[k]!==j)continue;
      order.push(j);rec(mask|1<<j,k+(activeSet.has(j)?1:0));order.pop();
    }
  };
  rec(0,0);
  const [a,b,c,d]=counts;
  const total=a+b+c+d,score=Math.max(2*a+b,a+2*b,2*c+d,c+2*d);
  unique.add(counts.join(","));
  if(score>total)throw Error("boundary inequality failed");
  if(score*maxTotal>maxScore*total){maxScore=score;maxTotal=total}
  paths+=total;
 }
 const gate=11;
 const gateDegree=pred.slice(0,gate).filter((_,i)=>!(pred[gate]>>i&1)).length+pred.slice(gate+1).filter(p=>!(p>>gate&1)).length;
 if(gateDegree!==7||(pred[gate]&31)!==31||words.length!==26||maxScore!==28||maxTotal!==28)throw Error("unexpected certificate");
 return {active,words:words.length,uniqueRows:unique.size,paths,maxScore,maxTotal,gate,gateDegree};
}

console.log(JSON.stringify(verify()));
