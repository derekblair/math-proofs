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
const [knownPath,closurePath,...ledgers]=process.argv.slice(3,7);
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


const C=new Set(fs.readFileSync(process.argv[4],'utf8').trim().split('\n'));
const shape=a=>a.filter(x=>x>0).sort((a,b)=>a-b).join(',');
const vec=i=>[0,Math.floor(i/3),i%3];
const cache=new Map();
function intervals(G,p){
 const key=G.map(a=>a.join(',')).sort().join(':')+'#'+p;
 if(cache.has(key))return cache.get(key);
 const n=G.reduce((s,a)=>s+a[1],0),n0=Math.floor(n/3);
 const H=[0,1,2].map(c=>n0+Number((c-p+3)%3<n%3));
 const lo=Array(9).fill(Infinity),hi=Array(9).fill(-Infinity),Y=Array(9).fill(0);
 function dfs(i,s){
  if(i===G.length){
   if(s.some(t=>t!==0))throw Error('bad endpoint');
   for(let k=0;k<9;k++){lo[k]=Math.min(lo[k],Y[k]);hi[k]=Math.max(hi[k],Y[k]);}
   return;
  }
  const [j,r]=G[i], u=vec(j);
  for(let x=0;x<=Math.min(s[0],r);x++)for(let y=0;y<=Math.min(s[1],r-x);y++){
   const z=r-x-y;if(z>s[2])continue;
   const h=[x,y,z];
   for(let a=0;a<3;a++)for(let b=0;b<3;b++)Y[3*a+(b-u[a]+3)%3]+=h[b];
   dfs(i+1,s.map((t,b)=>t-h[b]));
   for(let a=0;a<3;a++)for(let b=0;b<3;b++)Y[3*a+(b-u[a]+3)%3]-=h[b];
  }
 }
 dfs(0,H);
 if(lo.some(x=>!Number.isFinite(x)))throw Error('empty exact histogram');
 const out=[lo,hi];cache.set(key,out);return out;
}
function check(z, P){
 const r=z.slice(),g=[];
 for(const a of P){
  if(a.length!==9||a.some(t=>!Number.isInteger(t)||t<0))throw Error('positive integer inputs');
  const G=[];a.forEach((t,i)=>{if(t){G.push([i,t]);r[i]-=t;}});
  if(G.length<2)throw Error('not mixed');
  g.push(G);
 }
 if(r.some(t=>t<0))throw Error('capacity');
 if(!C.has(shape(r.concat(g.map(A=>A.reduce((s,a)=>s+a[1],0))))))throw Error('uncertified coarsening');
 const v=r.map(t=>t%3);
 const nn=g.flat().reduce((s,a)=>s+a[1],0)+v.reduce((s,t)=>s+t,0),h=(nn-1)/3;
 if(!Number.isInteger(h))throw Error('dimension residue');
 const pure=v.flatMap((n,i)=>n?[[0,1,2].map(p=>[0,1,2].flatMap(j=>Array.from({length:n},(_,t)=>3*j+(p+t-vec(i)[j]+3)%3)))]:[]);
 for(let p=0;p<3**g.length;p++){
  const L=Array.from({length:9},(_,j)=>h-Math.floor(j/3));
  const U=Array.from({length:9},(_,j)=>h+1+Math.floor(j/3));
  g.forEach((G,i)=>{
   const [l,u]=intervals(G,Math.floor(p/3**i)%3);
   for(let j=0;j<9;j++){L[j]-=l[j];U[j]-=u[j];}
  });
  if(U.some((t,j)=>t<0||t<L[j]))continue;
  const S=Array(9).fill(0);
  function rec(i){
   if(i===pure.length)return S.every((t,j)=>t>=L[j]);
   for(const R of pure[i]){
    for(const j of R)S[j]++;
    const ok=S.every((t,j)=>t<=U[j])&&rec(i+1);
    for(const j of R)S[j]--;
    if(ok)return true;
   }return false;
  }
  if(rec(0))return true;
 }
 return false;
}
const split=x=>x.split(',').map(Number);
const witness=process.argv[2],mode=process.argv[7];
if(mode==='singletons')for(const l of fs.readFileSync(witness,'utf8').trim().split('\n')){
 const [q,w,F,_,pp]=l.split('\t'),Q=split(q),N=Q.filter(v=>v===1).length;
 const pp2=pp.split(';').map(split),old=priorExact(Q);
 const z=Q.slice(), count=new Map();
 for(const m of z)count.set(m,(count.get(m)||0)+1);
 let countRaw=0,hits=0; 
 function label(i){
  if(i===9){
   if(old(z))return;
   countRaw++;
   const x=Array.from({length:9},(_,i)=>i).sort((a,b)=>z[a]-z[b]||a-b);
   for(const [u,v,a,b,c,d] of pp2){
    const P=[Array(9).fill(0),Array(9).fill(0)];
    if(u&v)throw Error('slot overlap');
    for(let j=0;j<N;j++){P[0][x[j]]=(u>>j)&1;P[1][x[j]]=(v>>j)&1;}
    P[0][x[N]]=a;P[1][x[N]]=c;
    if(Q.length>N+1){P[0][x[N+1]]=b;P[1][x[N+1]]=d;}else if(b||d)throw Error('absent partner');
    if(check(z,P)){hits++;break;}
   }
   return;
  }
  for(const [x,n] of count)if(n){count.set(x,n-1);z[i]=x;label(i+1);count.set(x,n);}
 }
 if(Q.length!==9)throw Error('unexpected shape');
 label(0);
 if(countRaw!==Number(w)||hits!==Number(F))throw Error([q,w,countRaw,F,hits].join(' '));
 console.log([q,w,hits].join('\t'));
}
else if(mode==='roster')for(const l of fs.readFileSync(witness,'utf8').trim().split('\n')){
 const [q,w]=l.split('\t'),Q=split(q),old=priorExact(Q),z=Q.slice(),count=new Map();
 if(z.length!==9)throw Error('unexpected roster shape');
 for(const m of z)count.set(m,(count.get(m)||0)+1);
 let N=0;
 function rec(i){
  if(i===9){if(!old(z)){N++;console.log([q,z.join(',')].join('\t'));}return;}
  for(const [x,n] of count)if(n){count.set(x,n-1);z[i]=x;rec(i+1);count.set(x,n);}
 }
 rec(0);
 if(N!==Number(w))throw Error('not the previous raw census '+q);
}
else for(const l of fs.readFileSync(witness,'utf8').trimEnd().split('\n')){
 const [q,z,P]=l.split('\t');
 if(!P)continue;
 const a=split(z);
 if(shape(a)!==q||!check(a,P.split(';').map(split)))throw Error('bad literal witness '+l);
 console.log([q,z].join('\t'));
}
