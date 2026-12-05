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
function literal(res,P){
 const h=(P.reduce((s,g)=>s+g[2]+g[3],0)+res.reduce((s,r)=>s+r,0)-1)/3;
 if(!Number.isInteger(h))throw Error('balance size');
 const rules=res.flatMap((n,j)=>n?[[0,1,2].map(p=>[0,1,2].flatMap((r)=>Array.from({length:n},(_,u)=>3*r+(p+u+3-sig(j)[r])%3)))]:[]);
 for(let d=0;d<27;d++){
  const L=Array.from({length:9},(_,j)=>h-Math.floor(j/3));
  const U=Array.from({length:9},(_,j)=>h+1+Math.floor(j/3));
  for(let i=0;i<3;i++){
   const [a,b,k,num]=P[i],[l,u]=I(a,b,k,Math.floor(d/3**i)%3,num);
   for(let j=0;j<9;j++){L[j]-=l[j];U[j]-=u[j];}
  }
  if(U.some((v,j)=>v<0||v<L[j]))continue;
  const cur=Array(9).fill(0);
  function place(i){
   if(i===rules.length)return cur.every((v,j)=>v>=L[j]);
   for(const r of rules[i]){
    for(const j of r)cur[j]++;
    const ok=cur.every((v,j)=>v<=U[j])&&place(i+1);
    for(const j of r)cur[j]--;
    if(ok)return true;
   }
   return false;
  }
  if(place(0))return true;
 }
 return false;
}
function accepts(q,x,eligible){
 for(const P of eligible){
  const rem=q.slice(),parts=[];
  for(let t=0;t<12;t+=4){const [i,j,u,k]=P.slice(t,t+4);
   rem[i]-=u;rem[j]-=k;parts.push([x[i],x[j],k,u]);
  }
  const rs=Array(9).fill(0);for(let i=0;i<q.length;i++)rs[x[i]]=rem[i]%3;
  const key=rs.join('')+':'+parts.map(p=>p.join(',')).sort().join(':');
  let y=cache.get(key);if(y===undefined){y=literal(rs,parts);cache.set(key,y);}
  if(y)return true;
 }
 return false;
}
for(const a of fs.readFileSync(process.argv[2],'utf8').trim().split('\n')){
 const [qS,w,P]=a.split('\t'),q=qS.split(',').map(Number),pref=P.split(';').map(z=>z.split(',').map(Number)).sort((a,b)=>(a[2]+a[5]+a[8])-(b[2]+b[5]+b[8]));
 const prior=priorExact(q),m=q.slice();while(m.length<9)m.push(0);
 const count=new Map();for(const n of m)count.set(n,(count.get(n)||0)+1);
 const z=Array(9).fill(0);let N=0,old=0,F=0;
 function visit(i){
  if(i===9){
   N++;if(prior(z)){old++;return;}
   const x=Array.from({length:9},(_,i)=>i).sort((a,b)=>((z[a]||100)-(z[b]||100))||a-b);
   F+=accepts(q,x,pref);return;
  }
  for(const [a,n] of count)if(n){count.set(a,n-1);z[i]=a;visit(i+1);count.set(a,n);}
 }
 visit(0);
 if(N-old!==Number(w))throw Error('bad old count '+qS);
 console.log([qS,w,N,old,F,pref.length,cache.size].join('\t'));
 if(cache.size>500000)cache.clear();
}
