
function hex(x,y){return Math.max(Math.abs(x),Math.abs(y),Math.abs(x+y));}
function strips(W){
 const charts=[[],[],[],[],[],[]];
 for(let x=-W-2;x<=W+2;x++)for(let y=-W-2;y<=W+2;y++){
  if(!(x||y))continue;
  const a=Math.abs(x),b=Math.abs(y),c=Math.abs(x+y);
  const tests=[a<=W&&b<=2,c<=W&&b<=2,b<=W&&a<=2,c<=W&&a<=2,a<=W&&c<=2,b<=W&&c<=2];
  tests.forEach((t,i)=>{if(t)charts[i].push([x,y]);});
 }
 return charts;
}
function contains(a,b,c,[x,y]){return y%c===0&&(x-b*(y/c))%a===0;}
function census(W,limit){
 const cases=strips(W),small=cases[0].filter(([x,y])=>hex(x,y)<=2);
 let count=0,maximum=0,extremizers=[];
 for(let a=1;a<=limit;a++)for(let c=1;a*c<=limit;c++)for(let b=0;b<a;b++){
  if(small.some(v=>contains(a,b,c,v)))continue;
  if(!cases.every(r=>r.some(v=>contains(a,b,c,v))))continue;
  count++;
  if(a*c>maximum){maximum=a*c;extremizers=[];}
  if(a*c===maximum)extremizers.push([a,b,c]);
 }
 return {W,limit,count,maximum,extremizers};
}

const answer=census(14,244);
if (answer.count!==2729||answer.maximum!==196||JSON.stringify(answer.extremizers)!=="[[14,0,14]]") throw Error("Unexpected HNF result");
console.log(answer);
