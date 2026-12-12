/* Independent integer capacity verification via reachable deficit sinks. */
const fixtures=[[[116,104,96,64,0,64,0],[0,1,2,3,4,5],[0,1,2,3,4,6]],[[104,148,128,64,128,64,0,0],[0,1,3,4,5,7],[0,2,3,4,6,7]],[[1018,736,832,912,768,576,512,0,512,0],[0,2,3,5,7,8],[1,2,4,6,7,9]],[[122,112,64,32,64,0,0],[0,2,3,4,5,6],[1,2,3,4,5,6]],[[1018,864,576,912,768,576,512,0,512,0],[0,2,3,5,7,8],[1,2,4,6,7,9]],[[218,208,32,192,128,0,128,0],[0,2,3,4,5,6],[1,2,3,4,5,7]]],weights=[[[2,3,1],[3,4,1],[4,5,1]],[[0,1,4],[2,3,6],[2,5,1],[3,4,4],[4,5,6],[6,7,4]],[[1,2,1],[2,3,1],[3,5,1]],[[1,2,1],[2,3,1],[3,4,1]],[[1,2,1],[2,3,1],[3,5,1]],[[1,2,142],[2,3,132],[2,4,43],[3,4,104],[3,5,67],[4,5,72],[4,6,4],[5,6,78]]];
const results=[];
for(let idx=0;idx<fixtures.length;idx++){
 const [A,L,H]=fixtures[idx], W=weights[idx],n=A.length, E=[];
 const pred=Array.from({length:n},(_,i)=>A.reduce((m,x,j)=>m|((x>>i&1)<<j),0));
 function gen(p,mask){if(p.length===n){E.push(p);return;}
  for(let x=0;x<n;x++)if(!(mask>>x&1)&&!(pred[x]&~mask))gen([...p,x],mask|(1<<x));
 }gen([],0);const lookup=new Map(E.map((p,i)=>[p.join(","),i]));
 const J=H.slice(0,-1).map((h,i)=>[h,L[i+1]]);
 const D=E.map(p=>J.flatMap(([x,y])=>{
  if(p.indexOf(x)>p.indexOf(y))return [];
  const k=lookup.get(p.map(v=>v===x?y:v===y?x:v).join(","));
  return k===undefined?[]:[k];
 }));
 const q=E.map(p=>W.reduce((s,[x,y,w])=>s+w*(p.indexOf(y)<p.indexOf(x)?2:-1),0));
 const negative=q.flatMap((u,i)=>u<0?[i]:[]), positive=q.flatMap((u,i)=>u>0?[i]:[]);
 const S=E.length,T=S+1,C=Array.from({length:T+1},()=>new Map()),needed=negative.reduce((u,i)=>u-q[i],0);
 const add=(i,j,k)=>{C[i].set(j,k);C[j].set(i,0);};
 for(const i of negative){
  add(S,i,-q[i]);const seen=new Set([i]),list=[i];
  for(let r=0;r<list.length;r++)for(const j of D[list[r]])if(!seen.has(j)){seen.add(j);list.push(j);}
  for(const j of positive)if(seen.has(j))add(i,j,needed);
 }
 for(const j of positive)add(j,T,q[j]);
 let flow=0,steps=0;
 for(;;){let P=Array(T+1).fill(-1),list=[S];P[S]=S;
  for(let t=0;t<list.length&&P[T]<0;t++)for(const [j,k]of C[list[t]])if(k>0&&P[j]<0){P[j]=list[t];list.push(j);}
  if(P[T]<0)break;let k=Infinity;for(let x=T;x!==S;x=P[x])k=Math.min(k,C[P[x]].get(x));
  for(let x=T;x!==S;x=P[x]){const v=P[x];C[v].set(x,C[v].get(x)-k);C[x].set(v,C[x].get(v)+k);}flow+=k;steps++;
 }
 if(flow!==needed)throw Error("unfilled deficit "+idx);
 results.push({states:E.length,negative:negative.length,flow,augmentations:steps});
}
console.log(JSON.stringify(results));