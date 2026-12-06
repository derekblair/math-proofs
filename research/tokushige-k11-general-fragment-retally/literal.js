const fs=require("fs");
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


const cache=new Map();const rep=n=>n<2?1:2+(n-2)%3;

const oldPair=(()=>{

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
function totalPair(){
 let caseNames={}, counts={}, examples={};
 for(const a of I)if(a!==0&&a<neg(a))for(const b of I)if(b!==0&&b!==a)for(const c of I)if(c>0&&c!==a&&c>b){
  const opts=[[pairC(0,b),pairC(a,c)],[pairC(0,c),pairC(a,b)]];
  const type=opts.map(([u,v])=>[u[1][1]+v[1][1],u[2][1]+v[2][1]]);
  const tone=type.some(([D2,D3])=>D2===0||(D2===1&&D3<2))?'all':type.some(([D2])=>D2===1)?'tight':'none';
  caseNames[tone]=(caseNames[tone]??0)+1;
  counts[tone]??=[0,0];
  residues(leftovers([0,a,b,c]),1,(r,h)=>{
   const k=r.reduce((s,v,i)=>s+v*3**i,0);
   const ok=opts.some(([u,v])=>check(r,h,u,v));
   if(ok!==(tone==='all'||(tone==='tight'&&!strictExceptions.has(k))))throw Error('pair characterization');
   counts[tone][0]++;counts[tone][1]+=ok;
   if(!ok&&!examples[tone])examples[tone]=[[0,a,b,c],r,type];
  });
 }
 return {caseNames,counts,examples};
}
function minusPair(){
 let N=0,pos=0,sh=0,univ=0,allbad=0,ex=null;
 for(const a of I)if(a>0&&a<neg(a))for(const c of I)if(c>0&&c!==a)for(const d of I)if(d>0&&d!==a&&d!==c){
  const V=pairC(c,d),U=[1,2].map(w=>bounds([0,a],[0,w],[-1,-1],1));
  let count=0,n=0;
  residues(leftovers([0,a,c,d]),0,(r,h)=>{
   n++;const ok=U.some(u=>check(r,h,u,V));count+=ok;
   if(!ok&&!ex)ex=[[0,a,c,d],r,U,V];
  });
  N+=n;pos+=count;sh++;univ+=count===n;allbad+=count===0;
 }
 return {N,pos,sh,univ,allbad,ex};
}
function triplePair(e){
 let N=0,pos=0,sh=0,univ=0,allbad=0,ex=null;
 for(const a of I)if(a>0)for(const b of I)if(b>a){
  const t=[a,b],tn=t.map(neg).sort((x,y)=>x-y);
  if(a>tn[0]||(a===tn[0]&&b>tn[1]))continue;
  for(const c of leftovers([0,a,b]))if(t.join()!==tn.join()||c<neg(c))for(const d of leftovers([0,a,b,c])){
   const V=pairC(c,d),U=[[0,1,2],[0,2,1]].map(w=>bounds([0,a,b],w,[e,e,e],-e));
   let count=0,n=0;
   residues(leftovers([0,a,b,c,d]),1,(r,h)=>{
    n++;const ok=U.some(u=>check(r,h,u,V));count+=ok;
    if(!ok&&!ex)ex=[[0,a,b,c,d],r,U,V];
   });
   N+=n;pos+=count;sh++;univ+=count===n;allbad+=count===0;
 }
 }
 return {N,pos,sh,univ,allbad,ex};
}

function maxAccepted(r,h,A){
 const ids=r.map((x,i)=>i).filter(i=>r[i]),R=Array(9).fill(0), M=ids.map(i=>[0,1,2].map(p=>sign(i).flatMap((v,j)=>Array.from({length:r[i]},(_,k)=>j*3+(p+k+3-v)%3))));
 function variant(i,j,p){
  const d=Array(9).fill(0);
  sign(i).forEach((x,r)=>d[3*r+(p+3-x)%3]++);
  sign(j).forEach((x,r)=>d[3*r+(p+3-x)%3]--);
  return d;
 }
 const O=A.map(([[a,b],[c,d]])=>[0,1,2].flatMap(p=>[0,1,2].map(q=>variant(a,b,p).map((x,i)=>x+variant(c,d,q)[i]))));
 let best=0;
 function rec(i){
  if(i===ids.length){
   if(R.slice(0,3).some(x=>x<h||x>h+1))return;
   for(const rows of O)best=Math.max(best,rows.filter(row=>row.every((x,j)=>x+R[j]>=h-Math.floor(j/3)&&x+R[j]<=h+1+Math.floor(j/3))).length);
   return;
  }
  for(const m of M[i]){
   for(const j of m)R[j]++;
   if(R.slice(0,3).every(x=>x<=h+1))rec(i+1);
   for(const j of m)R[j]--;
   if(best===9)return;
  }
 }
 rec(0);return best;
}
function partial(){
 const counts={}, ex={}, by={}, rare=[];
 for(const a of I)if(a!==0&&a<neg(a))for(const b of I)if(b!==0&&b!==a)for(const c of I)if(c>0&&c!==a&&c>b){
  const pairs=[[[0,b],[a,c]],[[0,c],[a,b]]];
  const opts=pairs.map(p=>p.map(([i,j])=>pairC(i,j)));
  residues(leftovers([0,a,b,c]),1,(r,h)=>{
   const ok=opts.some(([u,v])=>check(r,h,u,v));
   const best=ok?9:maxAccepted(r,h,pairs);
   if((best===9)!==ok)throw Error('partial checking mismatch');
   const typ=opts.map(([u,v])=>[u[1][1]+v[1][1],u[2][1]+v[2][1]]);const name=typ.some(([d,c])=>d===0||(d===1&&c<2))?'all':typ.some(([d])=>d===1)?'tight':'none';
   by[name+':'+best]=(by[name+':'+best]??0)+1;
   if(best===5)rare.push([[0,a,b,c],r,typ]);
   counts[best]=(counts[best]??0)+1;
   if(!ex[best])ex[best]=[[0,a,b,c],r];
  });
 }
 return [counts,ex,by,rare];
}


const memo=new Map();
function accepted(r,a,b,c,d){
 const ord=(a*9+b)>(c*9+d)?[c,d,a,b]:[a,b,c,d];
 [a,b,c,d]=ord;
 const lo=r.reduce((x,y,i)=>x+(i===a||i===b||i===c||i===d?0:y)*3**i,0);
 const key=(((a*9+b)*9+c)*9+d)*3**9+lo;
 if(!memo.has(key)){
  const rc=r.slice();rc[a]=rc[b]=rc[c]=rc[d]=0;
  const h=(rc.reduce((x,y)=>x+y,0)-1)/3;
  if(!Number.isInteger(h)||h<0)throw Error('wrong residual');
  const U=pairC(a,b),V=pairC(c,d);
  memo.set(key,check(rc,h,U,V)?9:maxAccepted(rc,h,[[[a,b],[c,d]]]));
 }
 return memo.get(key);
}

return function(z,sel,need){
 const A=sel.map(n=>I.filter(i=>z[i]===n)),r=z.map(n=>n%3);
 for(const a of A[0])for(const b of A[1])for(const c of A[2])if(a!==c)for(const d of A[3])if(b!==d)
  if(accepted(r,a,b,c,d)>=need)return true;
 return false;
};
})();

const sig=n=>[0,Math.floor(n/3),n%3];
function interval(a,b,k,p,num){
 const m=k+num, even=Math.floor(m/3),r=m%3,H=[0,1,2].map(c=>even+Number((c-p+3)%3<r));
 const A=sig(a),B=sig(b),lo=[],hi=[],F=[];
 for(let f=0;f<=Math.min(num,H[0]);f++)for(let g=0;g<=Math.min(num-f,H[1]);g++){
  const hh=num-f-g;if(hh<=H[2])F.push([f,g,hh]);
 }
 if(!F.length)throw Error('infeasible small histogram');
 for(let row=0;row<3;row++)for(let h=0;h<3;h++){
  let u=(h+A[row])%3,v=(h+B[row])%3;
  const actual=F.map(f=>H[v]+f[u]-f[v]);
  lo.push(Math.min(...actual));hi.push(Math.max(...actual));
 }
 return [lo,hi];
}
const it=new Map();
function I(a,b,k,p,num){
 const t=a+':'+b+':'+k+':'+p+':'+num;
 if(!it.has(t))it.set(t,interval(a,b,k,p,num));
 return it.get(t);
}
function test(res,a,b,c,d,k,l,u,v){
 const h=(u+k+v+l+res.reduce((x,y)=>x+y,0)-1)/3;
 if(!Number.isInteger(h))throw Error('old pure block quotient');
 const rules=[];
 for(let i=0;i<9;i++)if(res[i]){
  const S=sig(i),n=res[i];
  const p=[];for(let b=0;b<3;b++){
   const E=[];for(let r=0;r<3;r++)for(let j=0;j<n;j++)E.push(3*r+(b+j+3-S[r])%3);
   p.push(E);
  }
  rules.push(p);
 }
 for(let p=0;p<3;p++)for(let q=0;q<3;q++){
  const [l1,h1]=I(a,b,k,p,u),[l2,h2]=I(c,d,l,q,v);
  const x=Array(9).fill(0);
  const L=x.map((_,i)=>h-Math.floor(i/3)-l1[i]-l2[i]);
  const U=x.map((_,i)=>h+1+Math.floor(i/3)-h1[i]-h2[i]);
  if(U.some((z,i)=>z<0||z<L[i]))continue;
  function rec(i){
   if(i===rules.length)return x.every((t,j)=>t>=L[j]);
   for(const P of rules[i]){
    for(const j of P)x[j]++;
    const ok=x.every((v,j)=>v<=U[j])&&rec(i+1);
    for(const j of P)x[j]--;
    if(ok)return true;
   }
   return false;
  }
  if(rec(0))return true;
 }
 return false;
}

function accepts(q,x,eligible){
 for(const [i,j,r,s,k,l,t,u] of eligible){
  const rem=q.slice();rem[i]-=r;rem[j]-=s;rem[k]-=t;rem[l]-=u;
  const rs=Array(9).fill(0);for(let b=0;b<q.length;b++)rs[x[b]]=rem[b]%3;
  const A=[x[i],x[j],s,r],B=[x[k],x[l],u,t];
  const z=rs.join('')+':'+[A.join(','),B.join(',')].sort().join(':');
  let y=cache.get(z);
  if(y===undefined){y=test(rs,x[i],x[j],x[k],x[l],s,u,r,t);cache.set(z,y);}
  if(y)return true;
 }
 return false;
}
for(const a of fs.readFileSync(process.argv[2],'utf8').trim().split('\n')){
 const [qS,w,G,K,Fold,P]=a.split('\t'),q=qS.split(',').map(Number),pref=P.split(';').map(z=>z.split(',').map(Number)).sort((a,b)=>(a[2]+a[6])-(b[2]+b[6]));
 const pairing=G.split(',').map(Number),need=Number(K);
 const prior=priorExact(q),m=q.slice();while(m.length<9)m.push(0);
 const count=new Map();for(const n of m)count.set(n,(count.get(n)||0)+1);
 const z=Array(9).fill(0);let N=0,old=0,oldPairCount=0,F=0;
 function visit(i){
  if(i===9){
   N++;if(prior(z)){old++;return;}
   if(Fold!=='0' && oldPair(z,pairing,need)){oldPairCount++;return;}
   const x=Array.from({length:9},(_,i)=>i).sort((a,b)=>((z[a]||100)-(z[b]||100))||a-b);
   F+=accepts(q,x,pref);return;
  }
  for(const [a,n] of count)if(n){count.set(a,n-1);z[i]=a;visit(i+1);count.set(a,n);}
 }
 visit(0);
 if(oldPairCount!==Number(Fold))throw Error('old pair mismatch '+qS);
 if(N-old!==Number(w))throw Error('bad old count');
 console.log([qS,w,N,old,Fold,F,pref.length,cache.size].join('\t'));
 if(cache.size>2000000)cache.clear();
}
