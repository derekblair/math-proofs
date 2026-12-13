function fvs(n,E){
 let best=n;
 for(let S=0;S<1<<n;S++){
  let R=S,c=0;
  while(R){let old=R;for(let v=0;v<n;v++)if(R>>v&1&&!E.some(([u,w])=>w===v&&(R>>u&1)))R^=1<<v,c++;if(old===R)break;}
  if(!R)best=Math.min(best,n-c);
 }
 return best;
}
function lexMin(n,E){
 const N=2*n+2*E.length,U=(1<<N)-1,A=Array(N).fill(0);
 const below=(u,v)=>A[v]|=1<<u;
 for(let v=0;v<n;v++)below(v,n+v);
 for(let i=0;i<E.length;i++){
  let [u,v]=E[i], t=2*n+2*i+1,s=t-1;
  below(u,n+v);below(u,t);below(s,t);below(s,n+v);
 }
 for(let i=0;i<N;i++)for(let v=0;v<N;v++)if(A[v]>>i&1)A[v]|=A[i];
 let Q=new Map([[0,new Int16Array(N).fill(32767)]]), sols=0;
 for(let d=0;d<N;d++){
  let W=new Map;
  for(const [S,row] of Q)for(let j=0;j<N;j++)if(!(S>>j&1)&&(S&A[j])===A[j]){
   let T=S|1<<j;if(!W.has(T))W.set(T,new Int16Array(N).fill(32767));let z=W.get(T);
   if(!S)z[j]=0;
   else for(let i=0;i<N;i++)if(S>>i&1)z[j]=Math.min(z[j],row[i]+Number(!(A[j]>>i&1)));
  }
  Q=W;sols+=Q.size;
 }
 return [Math.min(...Q.get(U)),sols];
}
let seed=759;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%n;}
let cases=0,states=0;
for(let n=1;n<=5;n++){
 let pairs=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j)pairs.push([i,j]);
 for(let z=0;z<(n<=3?(1<<pairs.length):110);z++){
  let E=n<=3?pairs.filter((_,i)=>z>>i&1):pairs.slice().sort(()=>rng(2)?1:-1).slice(0,rng(5));
  if(2*n+2*E.length>22)continue;
  let [j,s]=lexMin(n,E);if(j!==n+E.length-1+fvs(n,E))throw Error(JSON.stringify({n,E,j}));
  states+=s;cases++;
 }
}
console.log(JSON.stringify({cases,states}));