function replay(){
const assert=(x,m="assert")=>{if(!x)throw Error(m);};
const range=n=>Array.from({length:n},(_,i)=>i), id=(a,b,n)=>a*n+b, de=(q,n)=>[Math.floor(q/n),q%n];
const mod=(x,n)=>(x%n+n)%n;
function base(m,S,di=true){const n=m*(di?2:1), mul=(a,b)=>di?((Math.floor(a/m)^Math.floor(b/m))*m+mod((a%m)+(a>=m?-1:1)*(b%m),m)):(a+b)%m;
 const inv=range(n).map(a=>range(n).find(b=>mul(a,b)===0)),G=range(n).map(a=>new Set(S.map(s=>mul(a,s))));return {n,S,mul,inv,G};}
function edited(B,del,ins){const G=B.G.map(x=>new Set(x));for(const[a,b]of del){assert(G[a].delete(b));assert(G[b].delete(a));}for(const[a,b]of ins){assert(!G[a].has(b));G[a].add(b);G[b].add(a);}return G;}
function darts(G){return G.flatMap((ns,a)=>Array.from(ns,b=>[a,b]));}
function row(G,start,h){const n=G.length,out=[new Map([[id(...start,n),1n]])];for(let t=1;t<=h;t++){const v=new Map();for(const [k,c] of out.at(-1)){const [a,b]=de(k,n);for(const d of G[b])if(d!==a){const z=id(b,d,n);v.set(z,(v.get(z)||0n)+c);}}out.push(v);}return out;}
function direct(G,h){const n=G.length,out=Array(h).fill(0n);for(const a of darts(G)){const R=row(G,a,h);for(let j=1;j<=h;j++)out[j-1]+=R[j].get(id(...a,n))||0n;}return out;}
function update(B,G,h,del,ins){
 const {n,S,mul,inv}=B,H=B.G,u=new Set(del.concat(ins).flat()), V=[...new Set(darts(G).concat(darts(H)).filter(([a,b])=>u.has(a)||u.has(b)).map(a=>id(...a,n)))].map(e=>de(e,n));
 const k=V.length;
 const T=Array.from({length:h+1},()=>Array(k*k).fill(0n));
 const has=(Q,[a,b],[c,d])=>b===c&&a!==d&&Q[a].has(b)&&Q[c].has(d);
 const E=Array(k*k).fill(0n), R=S.map(s=>row(H,[0,s],h)), p=S.map(s=>id(0,s,n));
 const full=[...new Set(darts(G).concat(darts(H)).map(a=>id(...a,n)))];
 const q0=new Set(V.map(a=>id(...a,n)));
 for(const a of full)for(const b of full)if(has(G,de(a,n),de(b,n))!==has(H,de(a,n),de(b,n)))assert(q0.has(a)&&q0.has(b),"rank");
 for(let i=0;i<k;i++)for(let j=0;j<k;j++)E[i*k+j]=BigInt(has(G,V[i],V[j]))-BigInt(has(H,V[i],V[j]));
 for(let i=0;i<k;i++)for(let j=0;j<k;j++)for(let l=0;l<k;l++){
   const e=E[i*k+l]; if(!e)continue;
   if(l===j) T[1][i*k+j]+=e;
   const [a,b]=V[l]; const t=S.indexOf(mul(inv[a],b)); if(t<0)continue;
   const z=id(mul(inv[a],V[j][0]),mul(inv[a],V[j][1]),n);
   for(let q=1;q<h;q++)T[q+1][i*k+j]+=e*(R[t][q].get(z)||0n);
 }
 function pm(A,D,m){const Z=Array.from({length:h+1},()=>Array(k*k).fill(0n));for(let i=m;i<h;i++)for(let j=1;i+j<=h;j++){const X=A[i],Y=D[j],W=Z[i+j];for(let v=0;v<k;v++)for(let r=0;r<k;r++){const x=X[v*k+r];if(x)for(let w=0;w<k;w++)if(Y[r*k+w])W[v*k+w]+=x*Y[r*k+w];}}return Z;}
 let P=T;let f=1n;for(let i=2;i<=h;i++)f*=BigInt(i);
 const C=Array(h).fill(0n);for(let j=1;j<=h;j++){for(let i=j;i<=h;i++){const r=range(k).reduce((s,x)=>s+P[i][x*k+x],0n);C[i-1]+=(f/BigInt(j))*BigInt(i)*r;}if(j<h)P=pm(P,T,j);}
 return C.map((x,j)=>{assert(x%f===0n);return x/f+BigInt(n)*R.reduce((a,z,i)=>a+(z[j+1].get(p[i])||0n),0n);});
}
function dfs(G,o,l){let out=[];function go(p){if(p.length===l+1){out.push(p);return;}for(const v of G[p.at(-1)])if(!p.includes(v))go(p.concat(v));}go([o]);return out;}
const dis=(p,q)=>p.every(x=>!q.includes(x));
function through(G,[a,b],l){const out=[];for(const [u,v] of [[a,b],[b,a]])for(let j=0;j<l;j++)for(const P of dfs(G,u,j))for(const Q of dfs(G,v,l-1-j))if(dis(P,Q))out.push(P.slice().reverse().concat(Q));return out;}
const cy=(G,o,l)=>dfs(G,o,l-1).filter(p=>G[p.at(-1)].has(o));
function allRec(G,o,a,s,role){
 if(role){const l=Math.floor((a-2*s+(role===2?1:0))/2)+s;return dfs(G,o,l).map(p=>[p.slice(0,s+1),p.slice(s)]);}
 return dfs(G,o,s).flatMap(P=>cy(G,P.at(-1),a-2*s).filter(Q=>dis(P.slice(0,-1),Q)).map(Q=>[P,Q]));
}
function edgeIn(P,[a,b]){return P.some((v,i)=>i&&((v===a&&P[i-1]===b)||(v===b&&P[i-1]===a)));}
function editRec(G,e,a,s,role){
 if(role){const l=Math.floor((a-2*s+(role===2?1:0))/2)+s;return through(G,e,l).map(p=>[p.slice(0,s+1),p.slice(s)]);}
 let Z=[];
 for(const C of cy(G,e[0],a-2*s))if(edgeIn(C.concat(C[0]),e))for(let j=0;j<C.length;j++){const Q=C.slice(j).concat(C.slice(0,j));for(const P of dfs(G,Q[0],s))if(dis(P.slice(1),Q))Z.push([P.slice().reverse(),Q]);}
 for(const P of through(G,e,s))for(const Q of cy(G,P.at(-1),a-2*s))if(dis(P.slice(0,-1),Q))Z.push([P,Q]);
 return Z;
}
const bag=new Map(),key=x=>JSON.stringify(x);
function generated(B,G,a,s,role,del=[],ins=[]){
 const {n,H}=B, tr=(o,z)=>z.map(p=>p.map(x=>B.mul(B.inv[o],x)));
 const basis=allRec(B.G,0,a,s,role).map(r=>[null,r,1]);
 const lhs=range(n).map(o=>allRec(G,o,a,s,role).map(r=>[null,tr(o,r),1]));
 const expected=new Map(),actual=new Map();const put=(M,k,x)=>M.set(k,(M.get(k)||0)+x);
 for(let o=0;o<n;o++){
  const ref=allRec(B.G,o,a,s,role).map(r=>key(tr(o,r))).sort(); assert(key(ref)===key(basis.map(([t,r,m])=>key(r)).sort()),"base normal");
  for(const [t,r,w] of basis)put(expected,key([o,r]),-w);
  for(const [t,r,w] of lhs[o])put(expected,key([o,r]),w);
 }
 for(const [host,ls,sgn] of [[B.G,del,-1],[G,ins,1]]){
  const out=new Set(ls.flatMap(e=>editRec(host,e,a,s,role)).map(r=>key(r)));
  for(const txt of out){const r=JSON.parse(txt),o=r[0][0];put(actual,key([o,tr(o,r)]),sgn);}
 }
 const show=M=>key([...M].filter(x=>x[1]).sort());assert(show(actual)===show(expected),"delta anchors");
 const delta=[...actual].filter(x=>x[1]).map(([k,c])=>[...JSON.parse(k),c]);
 return {basis,lhs,delta};
}
const SCALE=27720n;
function val([A,B],[C,D]){const a=A.length>1,b=C.length>1;if((a?A[1]:B[1])===(b?C[1]:D.at(-1))||(a?A[1]:B.at(-1))===(b?C[1]:D[1]))return 0n;
 const q=B.filter(x=>D.includes(x)).length+A.length+C.length-2+(a||b?1:0);assert(q>0&&SCALE%BigInt(q)===0n);return SCALE/BigInt(q);}
function bil(A,B){let s=0n;for(const [i,r,a]of A)for(const[j,t,b]of B)if(i===null||j===null||i===j)s+=BigInt(a*b)*val(r,t);return s;}
function tri(A,B,C){let s=0n;const D=new Map();
for(const [k,[s,c],z]of C){const u=key([s,c.at(-1)]);if(!D.has(u))D.set(u,[]);D.get(u).push([k,c,z]);}
for(const [j,[S,p],b]of B)for(const [k,q,c]of D.get(key([S,p.at(-1)]))||[]){
 if(j!==null&&k!==null&&j!==k)continue;
 if(!dis(p.slice(1,-1),q.slice(1,-1)))continue;
 const R=[S,p.concat(q.slice(1,-1).reverse())];
 for(const [i,r,a]of A)if(i===null||((j===null||i===j)&&(k===null||i===k)))s+=BigInt(a*b*c)*val(r,R);
}return s;}
function fixture(name,B,del,ins,g,h){
 const L=edited(B,del,ins);for(const G of [L,B.G])for(let k=3;k<g;k++)assert(range(B.n).every(o=>!cy(G,o,k).length),name+" girth");
 const T=update(B,L,h,del,ins), W=direct(L,h);
 assert(T.every((x,i)=>x===W[i]),name+" trace");
 let a0=0n,num=0;
 for(let a=g;a<=h/2;a++){const b=h-a;for(let s=0;s<=Math.floor((a-g)/2);s++)for(let t=0;t<=Math.floor((b-g)/2);t++){
  const A=generated(B,L,a,s,0,del,ins),P=generated(B,L,b,t,0,del,ins),X=generated(B,L,b,t,1,del,ins),Y=generated(B,L,b,t,2,del,ins);
  num+=A.delta.length+P.delta.length+X.delta.length+Y.delta.length;
  const p=range(B.n).reduce((v,o)=>v+bil(A.lhs[o],P.lhs[o]),0n);
  assert(p===BigInt(B.n)*bil(A.basis,P.basis)+bil(A.delta,P.basis)+bil(A.basis,P.delta)+bil(A.delta,P.delta),name+" two");
  assert(p===range(B.n).reduce((v,o)=>v+tri(A.lhs[o],X.lhs[o],Y.lhs[o]),0n),name+" three");
  let q=BigInt(B.n)*tri(A.basis,X.basis,Y.basis);
  for(let m=1;m<8;m++)q+=tri(...[A,X,Y].map((x,i)=>m&(1<<i)?x.delta:x.basis));
  assert(q===p,name+" delta three");
  a0+=(a===b?1n:2n)*p;
 }}
 let cnt=range(B.n).reduce((p,o)=>p+cy(L,o,h).length,0)/(2*h); assert(Number.isInteger(cnt));
 assert(2n*BigInt(SCALE)*T.at(-1)-BigInt(h)*BigInt(a0)===4n*BigInt(h)*BigInt(SCALE)*BigInt(cnt),name+" brute");
 return [name,h,Number(T.at(-1)),Number(a0)/Number(SCALE),cnt,num];
}
const H=base(7,[7,8,10]), C8=base(8,[1,7],false), C9=base(9,[1,8],false), K=base(4,[1,2,3],false);
return [
 fixture("Heawood no edits",H,[],[],6,13),
 fixture("Heawood deletion",H,[[0,7]],[],6,13),
 fixture("Heawood two deletes",H,[[0,7],[1,8]],[],6,14),
 fixture("Heawood mixed",H,[[0,7],[1,8]],[[0,1]],3,8),
 fixture("C8 mixed short union",C8,[[0,1]],[[0,2]],5,11),
 fixture("C9 inserted chord",C9,[],[[0,4]],4,10),
 fixture("K4 delete",K,[[0,1],[0,2]],[],3,8)
];}
console.log(JSON.stringify(replay(),null,2));
