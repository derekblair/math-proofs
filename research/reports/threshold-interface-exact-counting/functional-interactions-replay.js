
const abs=x=>x<0n?-x:x, gcd=(x,y)=>y===0n?abs(x):gcd(y,x%y);
function f(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denom");if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return[a/d,b/d];}
const ad=(u,v)=>f(u[0]*v[1]+v[0]*u[1],u[1]*v[1]), sb=(u,v)=>ad(u,[-v[0],v[1]]), ml=(u,v)=>f(u[0]*v[0],u[1]*v[1]), dv=(u,v)=>f(u[0]*v[1],u[1]*v[0]),eq=(u,v)=>u[0]===v[0]&&u[1]===v[1];
const ok=(b,s)=>{if(!b)throw Error(s)}, bt=(x,i)=>(x>>>i)&1;
function wt(x){let z=0;for(;x;x&=x-1)z++;return z;}
const score=(x,a)=>a.reduce((s,v,i)=>s+v*bt(x,i),0);
let seed=482341;function r(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
function inv(A){
 let n=A.length,L=A.map((a,i)=>a.concat(Array.from({length:n},(_,j)=>f(Number(i===j)))));
 for(let col=0;col<n;col++){
  let i=L.findIndex((a,i)=>i>=col&&a[col][0]!==0n);if(i<0)return null;
  [L[col],L[i]]=[L[i],L[col]];let p=L[col][col];L[col]=L[col].map(v=>dv(v,p));
  for(let j=0;j<n;j++)if(j!==col){let q=L[j][col];L[j]=L[j].map((v,k)=>sb(v,ml(q,L[col][k])));}
 }
 return L.map(a=>a.slice(n));
}
function dot(u,v){return u.map((e,i)=>ml(e,v[i])).reduce(ad,f(0));}
function mm(u,M,v){return dot(u,M.map(w=>dot(w,v)));}
let grids=0,cells=0,ranks=0,weightedScores=0;
for(let a=2;a<=4;a++)for(let it=0;it<20;it++){
 let P=1<<a,Q=1<<a,g=Array.from({length:1+r(6)},()=>({a:Array.from({length:a},()=>r(13)-6),b:Array.from({length:a},()=>r(13)-6),t:r(13)-6,w:r(13)-6}));
 const X=Array.from({length:P},(_,i)=>i).filter(i=>it%2===0||wt(i)===Math.floor(a/2)),
 Y=Array.from({length:Q},(_,i)=>i).filter(i=>it%2===0||wt(i)===Math.ceil(a/2));
 const G=g.map(c=>X.map(x=>Y.map(y=>f(Number(score(x,c.a)+score(y,c.b)>=c.t)))));
 const m=G.length,L=X.length,R=Y.length;
 const rows=G.map(A=>A.map(q=>dv(q.reduce(ad,f(0)),f(R))));
 const cols=G.map(A=>Y.map((_,j)=>dv(A.reduce((s,q)=>ad(s,q[j]),f(0)),f(L))));
 const all=rows.map(q=>dv(q.reduce(ad,f(0)),f(L)));
 const D=G.map((A,j)=>A.flatMap((z,x)=>z.map((v,y)=>ad(sb(sb(v,rows[j][x]),cols[j][y]),all[j]))));
 let gram=[];
 for(let i=0;i<m;i++){
   let a=[];for(let j=0;j<m;j++){
     let F=ad(sb(sb(dv(dot(G[i].flat(),G[j].flat()),f(L*R)),dv(dot(rows[i],rows[j]),f(L))),dv(dot(cols[i],cols[j]),f(R))),ml(all[i],all[j]));
     ok(eq(F,dv(dot(D[i],D[j]),f(L*R))),"cross Gram equals centered dot");a.push(F);weightedScores++;}
   gram.push(a);}
 let piv=[];for(let i=0;i<m;i++){let T=piv.concat(i);if(inv(T.map(x=>T.map(y=>gram[x][y]))))piv=T;}
 let W=inv(piv.map(x=>piv.map(y=>gram[x][y]))),w=g.map(t=>f(t.w)),c=W.map(row=>dot(row,piv.map(x=>dot(gram[x],w))));
 let cof=w.map((wi,i)=>sb(wi,piv.includes(i)?c[piv.indexOf(i)]:f(0)));
 for(let x=0;x<L;x++)for(let y=0;y<R;y++){
   let raw=dot(w,G.map(g=>g[x][y])),mix=dot(c,piv.map(i=>G[i][x][y])),
   add=sb(ad(dot(cof,rows.map(z=>z[x])),dot(cof,cols.map(z=>z[y]))),dot(cof,all));
   ok(eq(raw,ad(mix,add)),"exact additive plus crossing gates");cells++;
 }
 grids++;ranks+=piv.length;
}
let rankCases=0,minorSteps=0,denEq=0,pivReads=0;
for(let rank=1;rank<=4;rank++)for(let it=0;it<12;it++){
 const P=5+r(2),Q=6+r(2),F=Array.from({length:P},(_,i)=>Array.from({length:rank},(_,j)=>BigInt(i<rank?Number(i===j):1+r(5)))),
 G=Array.from({length:rank},(_,i)=>Array.from({length:Q},(_,j)=>BigInt(1+(i+j*r(7))%11))),M=F.map(row=>Array.from({length:Q},(_,j)=>f(row.reduce((v,a,i)=>v+a*G[i][j],0n))));
 let I=[],J=[];
 while(true){
  const W=inv(I.map(i=>J.map(j=>M[i][j])));ok(W,"pivot invertible");
  let a=-1,b=-1;
  const common=W.flat().reduce((s,v)=>s*v[1],1n),Wij=W.map(y=>y.map(v=>v[0]*(common/v[1])));
  for(let x=0;x<P;x++)for(let y=0;y<Q;y++){
   const u=J.map(j=>M[x][j]),v=I.map(i=>M[i][y]),est=mm(u,W,v),
   A=u.reduce((s,t)=>s*t[1],1n),B=v.reduce((s,t)=>s*t[1],1n);
   const L=u.map(t=>t[0]*(A/t[1])),R=v.map(t=>t[0]*(B/t[1])),
   val=L.reduce((z,t,i)=>z+t*Wij[i].reduce((s,q,j)=>s+q*R[j],0n),0n),raw=dv(f(1),M[x][y]),
   d=raw[0]*val-raw[1]*common*A*B;
   ok((d===0n)===eq(est,M[x][y]),"row column cleared residual");denEq++;
   if(d!==0n&&a<0){a=x;b=y;}}
  if(a<0)break;
  I.push(a);J.push(b);pivReads++;minorSteps++;ok(I.length<=rank,"rank order bound");
 }
 rankCases++;
}
let interaction=0,bags=0;
for(let n=4;n<=10;n++)for(let it=0;it<12;it++){
 let arr=[...Array(n-2)].map((_,i)=>[i,i+1,i+2]),terms=arr.map(B=>({a:Array.from({length:n},(_,i)=>B.includes(i)?r(13)-6:0),t:r(11)-5,w:r(13)-6}));
 // Dense syntactic gates cancel; interaction proof applies to function.
 let t0={a:Array(n).fill(1),t:1,w:9};terms.push(t0,{...t0,w:-9});
 const F=x=>terms.reduce((s,g)=>s+g.w*Number(score(x,g.a)>=g.t),0);
 for(let i=0;i<n;i++)for(let j=i+3;j<n;j++)for(let x=0;x<1<<n;x++)if(!bt(x,i)&&!bt(x,j)){
    ok(F(x+(1<<i)+(1<<j))-F(x+(1<<i))-F(x+(1<<j))+F(x)===0,"cancellation derivative");interaction++;}
 const sub=(x,B)=>B.reduce((s,i)=>s|(bt(x,i)<<i),0);
 for(let x=0;x<1<<n;x++){
  let exact=arr.reduce((s,B)=>s+F(sub(x,B)),0)-arr.slice(1).reduce((s,B)=>s+F(sub(x,B.slice(0,2))),0);
  ok(exact===F(x),"bag tree Moebius identity");bags++;
 }
}
console.log({grids,cells,ranks,weightedScores,rankCases,minorSteps,denEq,pivReads,interaction,bags});
