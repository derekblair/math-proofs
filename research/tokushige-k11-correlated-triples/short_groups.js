(()=>{

function search(r,L,U){
 const ids=r.map((x,i)=>i).filter(i=>r[i]), z=Array.from({length:3},()=>[0,0,0]);
 function visit(j){
  if(j===ids.length)return z.every((a,i)=>a.every(x=>L[i]<=x&&x<=U[i]));
  let i=ids[j],v=[0,Math.floor(i/3),i%3],d=r[i];
  for(let p=0;p<3;p++){
   const w=v.flatMap((u,k)=>Array.from({length:d},(_,t)=>[k,(p+t+3-u)%3]));
   for(let [k,c] of w)z[k][c]++;
   const ok=z.every((a,k)=>a.every(x=>x<=U[k]))&&visit(j+1);
   for(let [k,c] of w)z[k][c]--;
   if(ok)return true;
  }
  return false;
 }
 return visit(0);
}
const neg=i=>((3-Math.floor(i/3))%3)*3 + ((3-i%3)%3);
let cases=[], total={};
for(let a=1;a<9;a++)if(a<neg(a))for(let b=1;b<9;b++)if(a!==b){
 const match2=Math.floor(a/3)===Math.floor(b/3),match3=a%3===b%3;
 const ids=Array.from({length:9},(_,i)=>i).filter(i=>![0,a,b].includes(i));
 let n=0,bad=0,ex=[];
 for(let x=0;x<3**6;x++){
  const r=Array(9).fill(0);ids.forEach((i,j)=>r[i]=Math.floor(x/3**j)%3);
  const t=r.reduce((s,v)=>s+v,0);if(t%3)continue;
  n++;const h=t/3, R=[0,match2?1:0,match3?2:1];
  if(!search(r,R.map(i=>h-i),R.map(i=>h+i))){bad++;if(ex.length<3)ex.push(r);}
 }
 const name=[+match2,+match3].join();
 total[name]??=[0,0,0];total[name][0]++;total[name][1]+=n;total[name][2]+=bad;
 cases.push([a,b,match2,match3,n,bad,ex]);
}

const got=JSON.stringify(total);
if(got!==JSON.stringify({"1,0":[7,1701,8],"0,0":[14,3402,2292],"0,1":[7,1701,1134]}))throw Error('independent roster '+got);
for(const [a,b,m,_,n,bad,ex] of cases)if(m){
 const predicted=[];
 for(let t=0;t<3;t++){
  const I=Array.from({length:9},(_,i)=>i).filter(i=>(Math.floor(i/3)+i%3)%3===t);
  if(I.some(i=>[0,a,b].includes(i)))continue;
  for(let d=1;d<=2;d++)predicted.push(Array.from({length:9},(_,i)=>I.includes(i)?d:0).join());
 }
 if(bad!==predicted.length||ex.length!==bad||ex.some(r=>!predicted.includes(r.join())))throw Error('exception shape');
}
console.log('independent signatures:',got);

})();
(()=>{

function search(r,L,U){
 const ids=r.map((x,i)=>i).filter(i=>r[i]), z=Array.from({length:3},()=>[0,0,0]);
 function visit(j){
  if(j===ids.length)return z.every((a,i)=>a.every(x=>L[i]<=x&&x<=U[i]));
  let i=ids[j],v=[0,Math.floor(i/3),i%3],d=r[i];
  for(let p=0;p<3;p++){
   const w=v.flatMap((u,k)=>Array.from({length:d},(_,t)=>[k,(p+t+3-u)%3]));
   for(let [k,c] of w)z[k][c]++;
   const ok=z.every((a,k)=>a.every(x=>x<=U[k]))&&visit(j+1);
   for(let [k,c] of w)z[k][c]--;
   if(ok)return true;
  }
  return false;
 }
 return visit(0);
}
const neg=i=>((3-Math.floor(i/3))%3)*3 + ((3-i%3)%3);

let N=0,bad=[];
for(let a=1;a<9;a++)if(a<neg(a))for(let b=1;b<9;b++)if(a!==b){
 const ids=Array.from({length:9},(_,i)=>i).filter(i=>![0,a,b].includes(i));
 const sv=[0,0,0], av=[0,Math.floor(a/3),a%3],bv=[0,Math.floor(b/3),b%3];
 let masks=[];
 for(let ds=0;ds<3;ds++)for(let da=0;da<3;da++){
  if(ds&&da)continue;
  const D=sv.map((v,i)=>{
   let d=[0,0,0];d[(ds-v+3)%3]++;d[(da-av[i]+3)%3]++;d[(3-bv[i])%3]--;
   return [Math.min(...d),Math.max(...d)];
  });
  masks.push([ds,da,D]);
 }
 for(let x=0;x<3**6;x++){
  const r=Array(9).fill(0);ids.forEach((i,j)=>r[i]=Math.floor(x/3**j)%3);
  const t=r.reduce((s,v)=>s+v,0);if(t%3)continue;
  N++;const h=t/3;
  let z=masks.find(([ds,da,D])=>search(r,D.map(([lo],i)=>h-i-lo),D.map(([lo,hi],i)=>h+i+1-hi)));
  if(!z)bad.push([a,b,r,t]);
 }
}
if(N!==6804||bad.length)throw Error('bad correlation');
console.log("joint (1,1,2)",N,bad.length);
})();
(()=>{

function search(r,L,U){
 const ids=r.map((x,i)=>i).filter(i=>r[i]), z=Array.from({length:3},()=>[0,0,0]);
 function visit(j){
  if(j===ids.length)return z.every((a,i)=>a.every(x=>L[i]<=x&&x<=U[i]));
  let i=ids[j],v=[0,Math.floor(i/3),i%3],d=r[i];
  for(let p=0;p<3;p++){
   const w=v.flatMap((u,k)=>Array.from({length:d},(_,t)=>[k,(p+t+3-u)%3]));
   for(let [k,c] of w)z[k][c]++;
   const ok=z.every((a,k)=>a.every(x=>x<=U[k]))&&visit(j+1);
   for(let [k,c] of w)z[k][c]--;
   if(ok)return true;
  }
  return false;
 }
 return visit(0);
}

let checked=0,bad=[];
for(let a=1;a<9;a++){
 const sel=[0,a], other=Array.from({length:9},(_,i)=>i).filter(i=>!sel.includes(i));
 const sig=sel.map(i=>[0,Math.floor(i/3),i%3]), options=[];
 for(let w=1;w<=2;w++){
  const off=[0,w];
  const D=Array.from({length:3},(_,r)=>{let d=[1,1,1];for(let j=0;j<2;j++)d[(off[j]+3-sig[j][r])%3]--;return [Math.min(...d),Math.max(...d)];});
  options.push(D);
 }
 for(let w=0;w<3**7;w++){
  const r=Array(9).fill(0);other.forEach((i,j)=>r[i]=Math.floor(w/3**j)%3);
  const n=r.reduce((s,x)=>s+x,0);if(n%3)continue;
  checked++;const h=n/3;
  if(!options.some(D=>search(r,D.map(([lo],i)=>h-i-lo),D.map(([lo,hi],i)=>h+i+1-hi)))){bad.push([sel,r]);}
 }
}
if(checked!==5832||bad.length)throw Error('bad correlation');
console.log("joint (2,2)",checked,bad.length);
})();
(()=>{

function search(r,L,U){
 const ids=r.map((x,i)=>i).filter(i=>r[i]), z=Array.from({length:3},()=>[0,0,0]);
 function visit(j){
  if(j===ids.length)return z.every((a,i)=>a.every(x=>L[i]<=x&&x<=U[i]));
  let i=ids[j],v=[0,Math.floor(i/3),i%3],d=r[i];
  for(let p=0;p<3;p++){
   const w=v.flatMap((u,k)=>Array.from({length:d},(_,t)=>[k,(p+t+3-u)%3]));
   for(let [k,c] of w)z[k][c]++;
   const ok=z.every((a,k)=>a.every(x=>x<=U[k]))&&visit(j+1);
   for(let [k,c] of w)z[k][c]--;
   if(ok)return true;
  }
  return false;
 }
 return visit(0);
}

let checked=0,bad=[];
for(let a=1;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++){
 const sel=[0,a,b,c], other=Array.from({length:9},(_,i)=>i).filter(i=>!sel.includes(i));
 const sig=sel.map(i=>[0,Math.floor(i/3),i%3]), options=[];
 for(let w=0;w<27;w++){
  const off=[0,w%3,Math.floor(w/3)%3,Math.floor(w/9)%3];
  const D=Array.from({length:3},(_,r)=>{let d=[-1,-1,-1];for(let j=0;j<4;j++)d[(off[j]+3-sig[j][r])%3]++;return [Math.min(...d),Math.max(...d)];});
  if(D[0][0]===0&&D[0][1]===1)options.push(D);
 }
 for(let w=0;w<243;w++){
  const r=Array(9).fill(0);other.forEach((i,j)=>r[i]=Math.floor(w/3**j)%3);
  const n=r.reduce((s,x)=>s+x,0);if(n%3)continue;
  checked++;const h=n/3;
  if(!options.some(D=>search(r,D.map(([lo],i)=>h-i-lo),D.map(([lo,hi],i)=>h+i+1-hi)))){bad.push([sel,r]);}
 }
}
if(checked!==4536||bad.length)throw Error('bad correlation');
console.log("joint (1,1,1,1)",checked,bad.length);
})();
(()=>{

function search(r,L,U){
 const ids=r.map((x,i)=>i).filter(i=>r[i]), z=Array.from({length:3},()=>[0,0,0]);
 function visit(j){
  if(j===ids.length)return z.every((a,i)=>a.every(x=>L[i]<=x&&x<=U[i]));
  let i=ids[j],v=[0,Math.floor(i/3),i%3],d=r[i];
  for(let p=0;p<3;p++){
   const w=v.flatMap((u,k)=>Array.from({length:d},(_,t)=>[k,(p+t+3-u)%3]));
   for(let [k,c] of w)z[k][c]++;
   const ok=z.every((a,k)=>a.every(x=>x<=U[k]))&&visit(j+1);
   for(let [k,c] of w)z[k][c]--;
   if(ok)return true;
  }
  return false;
 }
 return visit(0);
}

let checked=0,bad=[];
for(let a=1;a<9;a++)for(let b=1;b<9;b++)for(let c=b+1;c<9;c++)if(a!==b&&a!==c){
 const sel=[0,a,b,c], other=Array.from({length:9},(_,i)=>i).filter(i=>!sel.includes(i));
 const sig=sel.map(i=>[0,Math.floor(i/3),i%3]), options=[];
 for(let w=0;w<3;w++)for(let sw=0;sw<2;sw++){
  const off=sw?[0,w,w,0]:[0,w,0,w];
  const D=Array.from({length:3},(_,r)=>{let d=[0,0,0];for(let j=0;j<4;j++)d[(off[j]+3-sig[j][r])%3]+=(j<2?1:-1);return [Math.min(...d),Math.max(...d)];});
  options.push(D);
 }
 for(let w=0;w<243;w++){
  const r=Array(9).fill(0);other.forEach((i,j)=>r[i]=Math.floor(w/3**j)%3);
  const n=r.reduce((s,x)=>s+x,0);if(n%3!==1)continue;
  checked++;const h=(n-1)/3;
  if(!options.some(D=>search(r,D.map(([lo],i)=>h-i-lo),D.map(([lo,hi],i)=>h+i+1-hi)))){bad.push([sel,r]);}
 }
}
if(checked!==13608||bad.length)throw Error('bad correlation');
console.log("joint (1,1,2,2)",checked,bad.length);
})();
(()=>{

function search(r,L,U){
 const ids=r.map((x,i)=>i).filter(i=>r[i]), z=Array.from({length:3},()=>[0,0,0]);
 function visit(j){
  if(j===ids.length)return z.every((a,i)=>a.every(x=>L[i]<=x&&x<=U[i]));
  let i=ids[j],v=[0,Math.floor(i/3),i%3],d=r[i];
  for(let p=0;p<3;p++){
   const w=v.flatMap((u,k)=>Array.from({length:d},(_,t)=>[k,(p+t+3-u)%3]));
   for(let [k,c] of w)z[k][c]++;
   const ok=z.every((a,k)=>a.every(x=>x<=U[k]))&&visit(j+1);
   for(let [k,c] of w)z[k][c]--;
   if(ok)return true;
  }
  return false;
 }
 return visit(0);
}

let checked=0,bad=[];
for(let a=1;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++){
 const sel=[0,a,b,c], other=Array.from({length:9},(_,i)=>i).filter(i=>!sel.includes(i));
 const sig=sel.map(i=>[0,Math.floor(i/3),i%3]), options=[];
 for(let w=0;w<27;w++){
  const off=[0,w%3,Math.floor(w/3)%3,Math.floor(w/9)%3];
  const D=Array.from({length:3},(_,r)=>{let d=[1,1,1];for(let j=0;j<4;j++)d[(off[j]+3-sig[j][r])%3]+=(j===0?1:-1);return [Math.min(...d),Math.max(...d)];});
  if(D[0][0]===0&&D[0][1]===1)options.push(D);
 }
 for(let w=0;w<243;w++){
  const r=Array(9).fill(0);other.forEach((i,j)=>r[i]=Math.floor(w/3**j)%3);
  const n=r.reduce((s,x)=>s+x,0);if(n%3)continue;
  checked++;const h=n/3;
  if(!options.some(D=>search(r,D.map(([lo],i)=>h-i-lo),D.map(([lo,hi],i)=>h+i+1-hi)))){bad.push([sel,r]);}
 }
}
if(checked!==4536||bad.length)throw Error('bad correlation');
console.log("joint (1,2,2,2)",checked,bad.length);
})();
