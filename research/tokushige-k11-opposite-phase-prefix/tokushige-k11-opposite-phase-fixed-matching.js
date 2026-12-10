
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

const sign=i=>[0,Math.floor(i/3),i%3];
const I=[0,1,2,3,4,5,6,7,8];
const leftovers=sel=>I.filter(i=>!sel.includes(i));
function bounds(ids,offs,signs,norm){
 return [0,1,2].map(r=>{let d=[norm,norm,norm];
  ids.forEach((i,j)=>{let s=sign(i)[r];d[(offs[j]+3-s)%3]+=signs[j];});
  return [Math.min(...d),Math.max(...d)];
 });
}
function residues(ids,mod,fn){
 for(let w=0;w<3**ids.length;w++){
  const r=Array(9).fill(0);
  ids.forEach((i,j)=>r[i]=Math.floor(w/3**j)%3);
  const t=r.reduce((a,b)=>a+b,0);if(t%3===mod)fn(r,(t-mod)/3);
 }
}
function check(r,h,u,v){
 let L=u.map(([lo,hi],i)=>h-i-lo-v[i][0]),U=u.map(([lo,hi],i)=>h+i+1-hi-v[i][1]);
 return search(r,L,U);
}
const strictExceptions=new Set([60,180,488,828,900,1476,1548,1620,2432,2674,4376,4618,4860,6594,6618,13128,13152,13176]);
function pairC(i,j){return bounds([i,j],[0,0],[1,-1],0);}

function antiVectors(a,b,c,d){
 const O=[];
 for(let p=0;p<3;p++){
  const v=Array(9).fill(0),q=(3-p)%3;
  for(let r=0;r<3;r++){
   v[3*r+(p+3-sign(a)[r])%3]++;
   v[3*r+(p+3-sign(b)[r])%3]--;
   v[3*r+(q+3-sign(c)[r])%3]++;
   v[3*r+(q+3-sign(d)[r])%3]--;
  }
  O.push(v);
 }
 return O;
}
function antiBest(r,h,A,need=3){
 const ids=r.map((x,i)=>i).filter(i=>r[i]),R=Array(9).fill(0);
 const M=ids.map(i=>[0,1,2].map(p=>sign(i).flatMap((v,j)=>Array.from({length:r[i]},(_,k)=>j*3+(p+k+3-v)%3))));
 let best=0;
 function rec(i){
  if(i===ids.length){
   if(R.slice(0,3).some(x=>x<h||x>h+1))return;
   for(const rows of A)best=Math.max(best,rows.filter(row=>row.every((x,j)=>x+R[j]>=h-Math.floor(j/3)&&x+R[j]<=h+1+Math.floor(j/3))).length);
   return;
  }
  for(const m of M[i]){
   for(const j of m)R[j]++;
   if(R.slice(0,3).every(x=>x<=h+1))rec(i+1);
   for(const j of m)R[j]--;
   if(best===need)return;
  }
 }
 rec(0);return best;
}

function oneMatch(){
 let h={},cat={}, bad=[],n=0;
 for(const a of I)if(a!==0&&a<neg(a))for(const b of I)if(b!==0&&b!==a)for(const c of I)if(c>0&&c!==b&&c!==a){
  const A=[antiVectors(0,b,a,c)], p=Math.floor(a/3),x=Math.floor(b/3),y=Math.floor(c/3);
  const certain=(x===0&&p===y)||((p-x-y)%3!==0);
  residues(leftovers([0,a,b,c]),1,(r,t)=>{
   let z=antiBest(r,t,A);n++;
   h[z]=(h[z]??0)+1;
   let k=[+certain,z].join(':');cat[k]=(cat[k]??0)+1;
   if((z===3)!==certain||z<2)bad.push([[0,a,b,c],r,z,certain]);
  });
 }
 return {n,h,cat,bad};
}

const E=[["0153",1476],["0178",180],["0348",1476],["0348",4860],["0357",828],["0357",1476],["0357",1548],["0358",1620],["0371",1476],["0372",1620],["0372",13128],["0381",900],["0381",1548],["0381",1620],["0456",13176],["0472",13128],["0546",13128],["0547",6618],["0547",13152],["0547",13176],["0571",828],["0571",1476],["0571",1548],["0581",1620]];

const ans=oneMatch(),actual=ans.bad.map(([s,r,z,y])=>{
 if(z!==2||!y)throw Error('unexpected exception');
 return [s.join(''),r.reduce((a,x,i)=>a+x*3**i,0)];
});
if(ans.n!==13608||ans.h[2]!==3912||ans.h[3]!==9696||JSON.stringify(E)!==JSON.stringify(actual))throw Error('fixed matching');
console.log(JSON.stringify({n:ans.n,h:ans.h,cat:ans.cat,exceptions:E}));
