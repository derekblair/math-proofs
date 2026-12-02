function experiment(){
const V=[0,1,2,3,4,5,6,7], pair=(a,b)=>8*Math.min(a,b)+Math.max(a,b),ends=e=>[e>>3,e&7];
function match(A){if(!A.length)return [[]];return A.slice(1).flatMap(b=>match(A.filter(x=>x!==A[0]&&x!==b)).map(P=>[pair(A[0],b),...P]));}
const Ms=match(V),N=Ms.length*8,cols=[];
const parity=(xs)=>xs.reduce((s,i)=>s^(1n<<BigInt(i)),0n);
const bm=E=>E.reduce((m,e)=>{let [a,b]=ends(e);return m|1<<a|1<<b},0);
function comp(P,M){if(!P.length)return true;let a=ends(P[0])[0],u=a,dm=new Map(),mm=new Map();for(const [D,A] of [[dm,P],[mm,M]])for(const e of A){let [x,y]=ends(e);D.set(x,y);D.set(y,x);}
let k=0;do{u=mm.get(dm.get(u));k++;}while(u!==a);return k===P.length;}
for(const P of Ms)for(let mask=0;mask<16;mask+=2){
 const p=P.filter((_,i)=>mask>>i&1), q=P.filter((_,i)=>!(mask>>i&1));cols.push({p,q,pm:bm(p),qm:bm(q)});
}
const compat=(M,{p,q,pm,qm})=>{
 const flip=[];for(const e of M){let [a,b]=ends(e);if(((pm>>a)&1)!==((pm>>b)&1))return null;flip.push((pm>>a)&1);}
 return comp(p,M.filter((_,j)=>flip[j]))&&comp(q,M.filter((_,j)=>!flip[j]))?flip:null;
};
let basis=new Map(),rank=0;
function add(x,b=0){while(x){let j=x.toString(2).length-1;if(!basis.has(j)){basis.set(j,[x,b]);rank++;return true;}let [r,s]=basis.get(j);x^=r;b^=s;}return !b;}
for(const M of Ms){
 const fc=cols.map(c=>compat(M,c));for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)for(const same of [true,false])add(parity(fc.flatMap((c,i)=>c&&((c[a]===c[b])===same)?[i]:[])));
}
const r0=rank;
const Ds=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]], tM=Ds.map(T=>[...T.map(x=>pair(...x)),pair(4,5),pair(6,7)]);
const fc=tM.map(M=>cols.map(c=>compat(M,c)));
function covT(P,M,f){
 const a=f[0],C=a?P.p:P.q, adj=Array.from({length:8},()=>[]);for(const e of [...C,...M.slice(2)]){let [u,v]=ends(e);adj[u].push(v);adj[v].push(u);}
 const G=[];for(let i=0;i<4;i++)if(i===0||!G.some(e=>ends(e).includes(i))){let u=i,v=-1;do{const w=adj[u].find(x=>x!==v);v=u;u=w;}while(u>=4);G.push(pair(i,u));}
 return Ds.findIndex(T=>T.every(x=>G.includes(pair(...x))));
}
return [0,1,2].map(scenario=>{
 const B=new Map(basis),r=r0;let ban=new Set(),ref=[];
 for(let t=0;t<3;t++)for(let z=0;z<N;z++){
  const f=fc[t][z];if(!f||f[2]!==f[3])continue;
  if(f[0]!==f[1]){
   const j=f[2]===f[0]?0:1;
   if(t===0&&j===0)ref.push(z);
   if((t===0&&j===1)||t===(scenario===1?1:2)||(scenario===2&&t===1&&j===1))ban.add(z);
  }else if(f[0]===f[2]){
   const a=covT(cols[z],tM[t],f);
   if(a<0)throw Error('bad cover');
   if(scenario===1||a!==1)ban.add(z);
  }
 }
 for(const x of ban)add(1n<<BigInt(x)); for(const x of ref.slice(1))add(1n<<BigInt(x));
 const r1=rank,possible=add(parity(ref),1);
 let sol=0n;const ones=[];for(const j of [...basis.keys()].sort((a,b)=>a-b)){let [L,c]=basis.get(j),q=sol&L;while(q){q&=q-1n;c^=1;}if(c){sol|=1n<<BigInt(j);ones.push(j);}} for(const x of ban)if(ones.includes(x))throw Error('bad forbid');if(ref.filter(x=>ones.includes(x)).length!==1)throw Error('bad target');
 for(const M of Ms){const vv=ones.map(i=>compat(M,cols[i])).filter(x=>x!==null);for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)for(const same of [true,false])if(vv.filter(x=>(x[a]===x[b])===same).length%2)throw Error('direct parity check');}
 basis.clear();for(const [j,a] of B)basis.set(j,a);rank=r;
 return {scenario,N,r0,r1,possible,forbidden:ban.size,ref:ref.length,refones:ref.filter(x=>ones.includes(x)),ones};
});
}
const z=experiment();
const expected=[[0,203,282,true,72,434,56],[1,203,306,true,96,434,86],[2,203,290,true,80,434,56]];
if(JSON.stringify(z.map(x=>[x.scenario,x.r0,x.r1,x.possible,x.forbidden,x.refones[0],x.ones.length]))!==JSON.stringify(expected))throw Error('unverified census');
console.log(JSON.stringify(z,null,2));
