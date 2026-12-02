// Node.js. Literal enumeration of each 12-step prefix, with exact integer counts.

const pred=[0,1,3,0,0,1,19,119,15,255,319,127,255,511,6143,24575,32767,8191,32767];
const first=[1,3];
const second=[2,3];
function replay() {
 const n=pred.length, cut=12, counts=new Map(), order=[];
 function visit(mask){
   if(order.length===cut){
     const code=(order.indexOf(first[0])>order.indexOf(first[1])?2:0)+(order.indexOf(second[0])>order.indexOf(second[1])?1:0);
     if([...first,...second].some(v=>!(mask>>v&1)))throw Error("comparison outside terminal ideal");
     if(!counts.has(mask))counts.set(mask,[0,0,0,0]);
     counts.get(mask)[code]++;
     return;
   }
   for(let i=0;i<n;i++)if(!(mask>>i&1)&&!(pred[i]&~mask)){
     order.push(i);
     visit(mask|1<<i);
     order.pop();
   }
 }
 visit(0);
 const degrees=pred.map(()=>0);
 for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(!(pred[j]>>i&1)){degrees[i]++;degrees[j]++;}
 if(Math.max(...degrees)!==7||counts.size!==10)throw Error("fixture geometry");
 let maxScore=0,maxTotal=1,paths=0;
 for(const [a,b,c,d] of counts.values()){
   const s=Math.max(2*a+b,a+2*b,2*c+d,c+2*d),t=a+b+c+d;
   paths+=t;
   if(s>t)throw Error("boundary certificate failure");
   if(s*maxTotal>maxScore*t){maxScore=s;maxTotal=t;}
 }
 if(maxScore!==11136||maxTotal!==11624)throw Error("unexpected worst ratio");
 return {terminalIdeals:counts.size,paths,worst:[maxScore,maxTotal], boundaryRows:[...counts]};
}

console.log(JSON.stringify(replay()));
