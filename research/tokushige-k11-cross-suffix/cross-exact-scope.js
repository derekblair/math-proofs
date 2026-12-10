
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

const E=[["0153",1476],["0178",180],["0348",1476],["0348",4860],["0357",828],["0357",1476],["0357",1548],["0358",1620],["0371",1476],["0372",1620],["0372",13128],["0381",900],["0381",1548],["0381",1620],["0456",13176],["0472",13128],["0546",13128],["0547",6618],["0547",13152],["0547",13176],["0571",828],["0571",1476],["0571",1548],["0581",1620]];


const CROSS_BAD=new Set("0518:828,0715:828,0813:828,0815:828,0738:1548,0542:6594,0542:6618,0746:6594,0746:6618,0756:6618,0857:828".split(","));
function orbit(m){let a=[];for(let p=0;p<3;p++)for(let q=0;q<3;q++){let n=0;for(let i=0;i<9;i++)if(m>>i&1)n|=1<<(3*((Math.floor(i/3)+p)%3)+(i%3+q)%3);a.push(n);}return [...new Set(a)];}

function all(a,b,c,d,r,h){ 
 const rows=[];for(let p=0;p<3;p++)for(let q=0;q<3;q++){ const v=Array(9).fill(0);for(let j=0;j<3;j++){v[3*j+(p+3-sign(a)[j])%3]++;v[3*j+(p+3-sign(b)[j])%3]--;v[3*j+(q+3-sign(c)[j])%3]++;v[3*j+(q+3-sign(d)[j])%3]--;}rows.push(v);}
 const ids=r.map((x,i)=>i).filter(i=>r[i]),R=Array(9).fill(0);
 const M=ids.map(i=>[0,1,2].map(p=>sign(i).flatMap((v,j)=>Array.from({length:r[i]},(_,k)=>j*3+(p+k+3-v)%3))));
 const masks = new Set();
 function rec(i){if(i===ids.length){if(R.slice(0,3).some(x=>x<h||x>h+1))return;let m=0;rows.forEach((row,b)=>{if(row.every((x,j)=>x+R[j]>=h-Math.floor(j/3)&&x+R[j]<=h+1+Math.floor(j/3)))m|=1<<b;});masks.add(m);return;}
 for(const m of M[i]){for(const j of m)R[j]++;if(R.slice(0,3).every(x=>x<=h+1))rec(i+1);for(const j of m)R[j]--;}
 }
 rec(0);return [...masks].filter(m=>![...masks].some(x=>m!==x&&(m&x)===m));
}

const crossOrbit=orbit(79);
const popCount=n=>n.toString(2).replace(/0/g,'').length;

const fs=require('fs');
const lines=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(l=>l.split(/\s+/)).filter(a=>a[2]==='yes');
const cache=new Map();
const norm=(i,a)=>(3+Math.floor(i/3)-Math.floor(a/3))%3*3+(3+i%3-a%3)%3;
function best(v,a,b,c,d){
 const r=v.map(n=>n%3);
 const arr=[a,b,c,d];for(const i of arr)r[i]=0;
 const h=(r.reduce((p,q)=>p+q,0)-1)/3;
 if(h<0||!Number.isInteger(h))throw Error('bad residual');
 const p=arr.map(i=>norm(i,a)),negate=p[2]>neg(p[2]);
 const z=i=>negate?neg(norm(i,a)):norm(i,a);
 const [_,bn,cn,dn]=arr.map(z);
 const key='0'+bn+cn+dn+':'+r.reduce((s,t,i)=>s+t*3**z(i),0);
 const pred=CROSS_BAD.has(key)?4:5;
 if(!cache.has(key)){
   const masks=all(a,b,c,d,r,h);
   const actual=Math.max(...masks.flatMap(i=>crossOrbit.map(j=>popCount(i&j))));
   if(actual!==pred)throw Error('literal mismatch '+key+' '+actual+' '+pred);
   cache.set(key,actual);
 }
 return cache.get(key);
}

const priorExact=(()=>{

function vec(i){return [0,Math.floor(i/3),i%3]}
function cert(res, grp){
 let n=grp.flat().reduce((a,b)=>a+b[1],0), a=res.reduce((a,b)=>a+b,0);
 let q=(a+n-1)/3, L=Array.from({length:9},(_,i)=>q-Math.floor(i/3)),U=Array.from({length:9},(_,i)=>q+1+Math.floor(i/3));
 // After constant quotient removal, candidate total dimension is a+n.

 let slots=res.map((r,i)=>[r,vec(i)]).filter(x=>x[0]);
 const moves=slots.map(([r,v])=>[0,1,2].map(p=>[0,1,2].flatMap(row=>Array.from({length:r},(_,k)=>3*row+(p+k+3-v[row])%3))));
 for(let phase=0;phase<3**grp.length;phase++){
  let lo=Array(9).fill(0),hi=Array(9).fill(0);
  for(let j=0;j<grp.length;j++){
   let g=grp[j],m=g.reduce((a,b)=>a+b[1],0),b=Math.floor(m/3),rr=m%3,p=Math.floor(phase/3**j)%3;
   let z=Array.from({length:3},()=>[0,0,0]);for(let [i,x] of g){let v=vec(i);v.forEach((c,k)=>z[k][c]+=x);}
   let H=[0,1,2].map(c=>b+(Number((c-p+3)%3<rr)));
   for(let row=0;row<3;row++)for(let c=0;c<3;c++){let F=z[row].map((e,s)=>[e,H[(s+c)%3]]);lo[row*3+c]+=Math.max(0,...F.map(([x,y])=>x+y-m));hi[row*3+c]+=F.reduce((v,[x,y])=>v+Math.min(x,y),0);}
  }
  function rec(j){
   if(j===slots.length)return lo.every((x,i)=>x>=L[i]);
   for(let vs of moves[j]){for(let k of vs)lo[k]++,hi[k]++;
     let pass=hi.every((x,i)=>x<=U[i])&&rec(j+1);
     for(let k of vs)lo[k]--,hi[k]--;
     if(pass)return true;
   }
   return false;
  }
  if(hi.every((x,i)=>x<=U[i])&&rec(0))return true;
 }
 return false;
}

function jointPlans(q,safe){
 const nz=(1<<q.length)-1,R=q.reduce((s,x)=>s+x%3,0), candidates=[], out=[];
 for(let i=1;i<=nz;i++){let js=q.map((_,j)=>j).filter(j=>i>>j&1);if(js.length<2)continue;
 let n=js.reduce((a,j)=>a+q[j],0),h=n-Math.max(...js.map(j=>q[j])),r=js.reduce((a,j)=>a+q[j]%3,0);
 if(n%3===0&&h<=3)candidates.push({i,n,h,r,js});}
 function rec(k,used,h,r,bs){
 if(bs.length){let target=q.filter((_,j)=>!(used>>j&1)).concat(bs.map(x=>x.n)).sort((a,b)=>a-b);if(safe.has(target.join()))out.push({r,bs});}
 for(let j=k;j<candidates.length;j++){let x=candidates[j];if(h+x.h<=3&&!(x.i&used))rec(j+1,used|x.i,h+x.h,r-x.r,bs.concat(x));}
 }
 rec(0,0,0,R,[]);
 return out;
}
function jointAccept(m,x,ps){
 for(let {r,bs} of ps){let dr=0,dc=0;
  for(let b of bs){let R=[0,0,0],C=[0,0,0];for(let i of b.js){R[Math.floor(x[i]/3)]+=m[i];C[x[i]%3]+=m[i];}
    dr+=b.n-Math.max(...R);dc+=b.n-Math.max(...C);
    if(dr>1||dc>2)break;
  }
  if(dr<=1&&dc<=2&&(dr===0||dc<=1||r!==4))return true;
 }
 return false;
}

const cache=new Map();
const pivotK=k=>k<2?1:2+(k-2)%3;
let calls=0;
function checkCached(x, m, g){
 const [a,b,i,j]=g;
 function test(ai,bi){
  calls++;
  const arms=[[x[a],x[ai],pivotK(m[ai])],[x[b],x[bi],pivotK(m[bi])]];
  for(const g of arms)if(g[2]===1&&g[0]>g[1])[g[0],g[1]]=[g[1],g[0]];
  arms.sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]);
  let res=Array(9).fill(0);
  for(let k=0;k<9;k++)if(k!==a&&k!==b&&k!==i&&k!==j)res[x[k]]=m[k]%3;
  const key=res.join('')+';'+arms.map(x=>x.join('')).join('');
  if(cache.has(key))return cache.get(key);
  const good=cert(res,arms.map(([a,b,k])=>[[a,1],[b,k]]));cache.set(key,good);return good;
 }
 return test(i,j)||test(j,i);
}
function groupPlans(q,cl){
 let out=[],R=q.reduce((a,b)=>a+b%3,0);
 for(let a=0;a<q.length;a++)for(let b=a+1;b<q.length;b++){
  let v=q[a],w=q[b];
  if(!((v===2&&w>=2)||(v===3&&(w===3||w===4))))continue;
  const tar=q.filter((_,i)=>i!==a&&i!==b).concat(v+w).sort((a,b)=>a-b);
  if(cl.has(tar.join()))out.push([a,b,v===2&&w===2,R!==10]);
 }
 return out;
}
function groupAccept(x,ps){
 return ps.some(([a,b,t,r])=>Math.floor(x[a]/3)===Math.floor(x[b]/3)||(t&&(r||x[a]%3===x[b]%3)));
}

const safe=new Set(),cl=new Set(),doubleShapes=new Set();
const [knownPath,closurePath,...ledgers]=process.argv.slice(3);
for(const l of fs.readFileSync(knownPath,'utf8').split('\n'))if(l.startsWith('known ')){
 const [,tag,...s]=l.split(/\s+/);if(tag==='0')safe.add(s.join());
}
for(const l of fs.readFileSync(closurePath,'utf8').trim().split('\n'))cl.add(l);
for(const lp of ledgers)for(const l of fs.readFileSync(lp,'utf8').split('\n'))if(/^\d/.test(l)){
 const a=l.split('\t');if(a[11]==='1'&&Number(a[9])>0)doubleShapes.add(a[1]);
}
if(safe.size!==626||cl.size!==2530)throw Error('bad old roster');
return function(q){
 const joint=jointPlans(q,safe),gs=groupPlans(q,cl),ops=[];
 if(doubleShapes.has(q.join()))for(let a=0;a<q.length;a++)if(q[a]===1)for(let b=a+1;b<q.length;b++)if(q[b]===1)
 for(let i=0;i<q.length;i++)if(i!==a&&i!==b)for(let j=i+1;j<q.length;j++)if(j!==a&&j!==b){
  const r=q.filter((_,k)=>![a,b,i,j].includes(k)).concat(q[i]+1,q[j]+1).sort((a,b)=>a-b);
  if(safe.has(r.join()))ops.push([a,b,i,j]);
 }
 const m=q.concat(Array(9-q.length).fill(0));
 return function(v){
   const x=Array.from({length:9},(_,i)=>i).sort((a,b)=>(v[a]||100)-(v[b]||100)||a-b);
   return jointAccept(m,x,joint)||groupAccept(x,gs)||ops.some(p=>checkCached(x,m,p));
 };
};
})();
for(const [q,w,yes,t,leaves,mass,bound,cutoff] of lines){
 const s=q.split(',').map(Number), num=Number(cutoff), sel=t.split(',').map(Number);
 const prior=priorExact(s.slice());let Old=0,F=0;
 if(num!==1+Number(BigInt(5)*BigInt(bound)/BigInt(mass)))throw Error('cutoff');
 while(s.length<9)s.unshift(0);
 const m=new Map();for(const x of s)m.set(x,(m.get(x)||0)+1);
 const z=Array(9).fill(0);let N=0,A=0;
 function search(i){
  if(i===9){
   N++;
   const rows=sel.map(x=>I.filter(i=>z[i]===x));let hit=false;
   outer:for(const a of rows[0])for(const b of rows[1])for(const c of rows[2])if(a!==c)for(const d of rows[3])if(b!==d)
     if(best(z,a,b,c,d)>=num){hit=true;break outer;}
   A+=hit; const old=prior(z);Old+=old;F+=hit&&!old;return;
  }
  for(const [v,n] of m)if(n>0){m.set(v,n-1);z[i]=v;search(i+1);m.set(v,n);}
 }
 search(0);
 if(N-Old!==Number(w))throw Error('prior residual mismatch '+q+' '+(N-Old)+' versus '+w);
 console.log([q,w,t,cutoff,N,A,Math.max(0,A+Number(w)-N),F,Old,cache.size].join('\t'));
}

