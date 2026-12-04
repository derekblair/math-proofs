const printResult = v => console.log(JSON.stringify(v));
function run(P){
const N=32, initial=[], M=Array(N+1).fill(-1);
for(let [a,b] of initial){M[a]=b;M[b]=a;}
const bit=x=>1n<<BigInt(x), bits=Array.from({length:33},(_,i)=>bit(i)), capNodes=100000;
let nodes=0,pathNodes=0,dead=false,sol=null;
function partners(x){
 let can=0n;
 for(let y=(x+1)%2;y<=N;y+=2)if(M[y]===-1&&y!==P&&Math.abs(x-y)>1)can|=bits[y];
 const recur=(u,d,V)=>{
  pathNodes++;
  if(d===3||d===7)can&=~bits[u];
  if(d===7||can===0n||dead)return;
  const xx=u-1, yy=u+1, zz=M[u];
  if(xx>=0&&!(V&bits[xx]))recur(xx,d+1,V|bits[xx]);
  if(yy<=N&&!(V&bits[yy]))recur(yy,d+1,V|bits[yy]);
  if(zz>=0&&!(V&bits[zz]))recur(zz,d+1,V|bits[zz]);
 };
 if(can)recur(x,0,bits[x]);return can;
}
const dfs=()=>{
 if(++nodes>=capNodes){dead=true;return;}
 let X=-1,S;
 for(let x=0;x<=N;x++)if(M[x]<0&&x!==P){
  const C=partners(x);if(dead||!C)return;
  let a=[];for(let y=0;y<=N;y++)if(C&bits[y])a.push(y);
  if(X===-1||S.length>a.length){X=x;S=a;}
  if(S.length===1)break;
 }
 if(X===-1){sol=M.flatMap((y,i)=>y>i?[[i,y]]:[]);return;}
 for(let y of S){
  M[X]=y;M[y]=X;dfs();if(sol||dead)return;M[X]=-1;M[y]=-1;
 }
};
dfs();return {P,sol,nodes,pathNodes,dead};
}
for(let p=2;p<=16;p+=2){const R=run(p);if(R.dead||R.sol)throw R;printResult(R);}