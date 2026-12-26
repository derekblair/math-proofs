'use strict';
console.log(JSON.stringify((() => {
let seed=0x171129d4;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%n;};
function can(v,s,t,jobs,n){
 const p=jobs.length,C=2*n+p+2,src=C-2,dst=C-1, M=Array.from({length:C},()=>Array(C).fill(0));
 for(let j=0;j<p;j++){M[src][j]=jobs[j][0];for(let k of jobs[j][1])if(v>>k&1)M[j][p+k]=jobs[j][0];}
 let goal=0;for(let i=0;i<2*n;i++)if(v>>i&1){const h=i%2?2:1;M[p+i][dst]=s+h*t[i>>1];goal+=M[p+i][dst];}
 let acc=0;for(;;){
  const pr=Array(C).fill(-1),queue=[src];pr[src]=src;
  for(let qi=0;qi<queue.length&&pr[dst]<0;qi++){const x=queue[qi];for(let y=0;y<C;y++)if(pr[y]<0&&M[x][y]>0){pr[y]=x;queue.push(y);}}
  if(pr[dst]<0)break;let a=goal;for(let i=dst;i!==src;i=pr[i])a=Math.min(a,M[pr[i]][i]);for(let i=dst;i!==src;i=pr[i]){M[pr[i]][i]-=a;M[i][pr[i]]+=a;}acc+=a;
 }
 return acc===goal;
}
let instances=0,yes=0,no=0,allocs=0;
for(let c=0;c<160;c++){
 const n=3+rnd(4), w=Array.from({length:n},()=>1+rnd(27)),T=w.reduce((a,b)=>a+b),A=1+rnd(T-1),X=T-A,Y=2*A,B=X+Y+1;
 const jobs=[...w.map((_,i)=>[B,[i*2,i*2+1]]),[X,Array.from({length:2*n},(_,i)=>i)],[Y,w.map((_,i)=>2*i+1)]];
 let subsets=0,flows=0;
 for(let m=0;m<1<<n;m++)if(w.reduce((a,b,i)=>a+((m>>i&1)?b:0),0)===A)subsets++;
 function dfs(i,left,mask){if(left===0){allocs++;if(can(mask,B,w,jobs,n))flows++;return;}if(2*n-i<left)return;dfs(i+1,left,mask);dfs(i+1,left-1,mask|1<<i);}
 dfs(0,n,0);if(flows!==subsets)throw Error('mismatch '+JSON.stringify({w,A,subsets,flows}));
 instances++;if(flows)yes++;else no++;
}
return {instances,yes,no,allocs};
})()));
