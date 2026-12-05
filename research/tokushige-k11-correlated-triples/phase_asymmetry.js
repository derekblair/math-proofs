
function test(q, high){
 const n=q.reduce((a,b)=>a+b,0), k=(n-1)/3;
 const L=[k,k-1,k-(high?1:0)], U=[k+1,k+2,k+(high?1:2)];
 const ids=q.map((x,i)=>i).filter(i=>q[i]);
 const z=Array.from({length:3},()=>[0,0,0]);
 function go(t){
   if(t===ids.length)return z.every((a,r)=>a.every(x=>L[r]<=x&&x<=U[r]));
   const i=ids[t],d=q[i],v=[0,Math.floor(i/3),i%3];
   for(let p=0;p<3;p++){
    const w=v.flatMap((u,j)=>Array.from({length:d},(_,k)=>[j,(p+k+3-u)%3]));
    for(const [j,c] of w)z[j][c]++;
    const ok=z.every((a,r)=>a.every(x=>x<=U[r]))&&go(t+1);
    for(const [j,c] of w)z[j][c]--;
    if(ok)return true;
   }
   return false;
 }
 return go(0);
}
let ids=[1,2,3,4,6,8],bad=[[],[]],N=0;
for(let k=0;k<3**6;k++){
 const q=Array(9).fill(0);ids.forEach((x,i)=>q[x]=Math.floor(k/3**i)%3);
 if(q.reduce((a,b)=>a+b,0)%3!==1)continue;
 N++;
 for(let j=0;j<2;j++)if(!test(q,j===0))bad[j].push([k,q]);
}
if(N!==243||bad.some(x=>x.length))throw Error('asymmetric residual census failure');
console.log('asymmetric residuals:',N,'for each asymmetric target, no failures');
const witnesses=[[60,27,27],[180,81,81],[828,1539,1539],[900,1458,1458],[1476,729,1458],[1548,729,810],[1620,729,729],[6594,13149,13149],[6618,13122,13122],[13128,6561,13122],[13152,6561,6588],[13176,6561,6561]];

const tightExceptions=[60,180,488,828,900,1476,1548,1620,2432,2674,4376,4618,4860,6594,6618,13128,13152,13176];
const restricted=tightExceptions.filter(i=>[0,5,7].every(t=>Math.floor(i/3**t)%3===0));
if(witnesses.map(x=>x[0]).join()!==restricted.join())throw Error('restricted exceptions');
for(const [q,A,B] of witnesses){
 const r=Array.from({length:9},(_,i)=>Math.floor(q/3**i)%3);
 if(r.reduce((s,v)=>s+v,0)!==4)throw Error('total4');
 for(const [j,p] of [A,B].entries()){
  const col=Array.from({length:3},()=>[0,0,0]);
  for(let i=0;i<9;i++){
   const a=Math.floor(p/3**i)%3;
   for(const [k,t] of [0,Math.floor(i/3),i%3].entries())
    for(let l=0;l<r[i];l++)col[k][(a+l+3-t)%3]++;
  }
  const lo=[1,0,j],hi=[2,3,2+j];
  if(!col.every((a,r)=>a.every(x=>x>=lo[r]&&x<=hi[r])))throw Error('witness '+q);
 }
}
console.log('literal exceptional witnesses:',2*witnesses.length);

