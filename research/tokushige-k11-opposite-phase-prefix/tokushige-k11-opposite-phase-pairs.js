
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
function antiScan(){
 let cats={}, hist={}, total=0, pos=0, both=0, onlyAnti=0, onlyInd=0, ex=null,countFail=0;
 for(const a of I)if(a!==0&&a<neg(a))for(const b of I)if(b!==0&&b!==a)for(const c of I)if(c>0&&c!==a&&c>b){
  const opts=[[pairC(0,b),pairC(a,c)],[pairC(0,c),pairC(a,b)]];
  const A=[antiVectors(0,b,a,c),antiVectors(0,c,a,b)];
  const type=opts.map(([u,v])=>[u[1][1]+v[1][1],u[2][1]+v[2][1]]);
  const tag=type.some(([d,e])=>d===0||(d===1&&e<2))?'all':type.some(([d])=>d===1)?'tight':'none';
  cats[tag]??=[0,0,0];
  residues(leftovers([0,a,b,c]),1,(r,h)=>{
   const old=opts.some(([u,v])=>check(r,h,u,v));
   const best=old?3:antiBest(r,h,A), good=best===3;
   const p= [0,Math.floor(a/3)], q=[Math.floor(b/3),Math.floor(c/3)];
   const certain=(p.slice().sort().join()===q.slice().sort().join())||((p[0]+p[1]-q[0]-q[1])%3!==0);
   if(good!==certain||(!good&&best!==2))throw Error('anti criterion mismatch');
   hist[best]=(hist[best]??0)+1;
   cats[tag][0]++;
   cats[tag][1]+=good;
   cats[tag][2]+=good&&!old;
   total++;pos+=good;both+=good&&old;onlyAnti+=good&&!old;onlyInd+=!good&&old;
   if(!good){countFail++;ex??=[[0,a,b,c],r,best];}
  });
 }
 return {cats,hist,total,pos,both,onlyAnti,onlyInd,ex,countFail};
}

const ans=antiScan();if(ans.total!==6804||ans.pos!==5346||ans.onlyAnti!==598||ans.countFail!==1458)throw Error('roster');console.log(JSON.stringify(ans));
