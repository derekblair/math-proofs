"use strict";
function matching(V){if(!V.length)return [[]];let A=[];for(let i=1;i<V.length;i++)for(const Q of matching(V.filter((_,j)=>j!==0&&j!==i)))A.push([[V[0],V[i]],...Q]);return A}
function stateSet(k){
 const n=2*k,V=[...Array(n).keys()],S=[];
 for(let x=1;x<((1<<n)-1);x+=2){ // orient red to contain port0, unordered
  const R=V.filter(i=>x>>i&1),B=V.filter(i=>!(x>>i&1));if(R.length%2)continue;
  for(let A of matching(R))for(let C of matching(B))S.push({A,C,x});
 }
 return S;
}
function rowProbe(k){
 const n=2*k,V=[...Array(n).keys()], S=stateSet(k), table=new Map;
 const set=(key,j)=>table.set(key,(table.get(key)||0n)|(1n<<BigInt(j)));
 function connect(P,eta,h,g){
  let bridge=0,counts=Array(h).fill(0);
  for(const [i,j]of P){
   const a=eta[i],b=eta[j]; if(a<0&&b<0)return null;
   if(a>=0)counts[a]++;
   if(b>=0)counts[b]++;
   if(a>=0&&b>=0){if(a===b)return null;bridge++}
  }
  if(bridge+g!==h-1)return null;
  if(g){counts[0]++;counts[1]++}
  return counts;
 }
 for(const [h,gh] of [[1,0],[2,0],[2,1]]){
  const a=k+2*(h-1)-gh;if(a>n)continue;const p=Array(n).fill(-1);
  function rec(i,c,untouched){
   if(i===n){
    if(c!==a)return;
    const pre=h+":"+gh+":"+p.join(",")+":";
    for(let j=0;j<S.length;j++){
     const {A,C,x}=S[j];for(let g=0;g<=gh;g++){
      const r=connect(A,p,h,g),b=connect(C,p,h,gh-g);if(!r||!b)continue;
      set(pre+(x&untouched)+":"+r.join(","),j);
      set(pre+((~x)&untouched)+":"+b.join(","),j);
     }
    }
    return;
   }
   if(c>a||c+n-i<a)return;
   for(let x=-1;x<h;x++){p[i]=x;rec(i+1,c+(x>=0),untouched|(x<0?1<<i:0))}
  }
  rec(0,0,0);
 }
 const G=new Map;
 function add(x,insert){while(x){const v=x.toString(2).length;if(G.has(v))x^=G.get(v);else{if(insert)G.set(v,x);return false}}return true}
 
 const P0=V.filter(i=>i%2===0).map(i=>[i,i+1]);const rhs=1n<<BigInt(S.length);
 for(const Q of matching(V)){
  const plant=conn(P0,Q);
  let valid=0n;for(let j=0;j<S.length;j++){
   const {A,C,x}=S[j];if(Q.some(([i,l])=>(x>>i&1)!==(x>>l&1)))continue;
   const ca=Q.filter(([i])=>x>>i&1),cb=Q.filter(([i])=>!(x>>i&1));
   if(conn(A,ca)&&conn(C,cb))valid|=1n<<BigInt(j);
  }
  add(valid|(plant?rhs:0n),true);
  for(let u=0;u<k;u++)for(let v=0;v<u;v++){
   let q=0n;for(let j=0;j<S.length;j++)if((valid>>BigInt(j)&1n)&&((S[j].x>>Q[u][0]&1)===(S[j].x>>Q[v][0]&1)))q|=1n<<BigInt(j);
   add(q|(plant?rhs:0n),true);
  }
 }
 function conn(P,Q){
  let e=[...P,...Q],vis=new Set([P[0][0]]),todo=[P[0][0]];for(let i=0;i<todo.length;i++)for(const [a,b]of e){let w=a===todo[i]?b:b===todo[i]?a:-1;if(w>=0&&!vis.has(w)){vis.add(w);todo.push(w)}}
  return vis.size===2*P.length;
 }
 for(const r of table.values())add(r,true);
 // Detect augmented linear inconsistency by checking final projected rank.
 const ZZ=new Map;let rr=0;for(let x of G.values()){x&=rhs-1n;while(x){let m=x.toString(2).length;if(ZZ.has(m))x^=ZZ.get(m);else{ZZ.set(m,x);rr++;break}}}
 const inconsistent=rr<G.size;
 
 const all=(1n<<BigInt(S.length))-1n;
 const sec=S.reduce((u,s,j)=>(s.A.length===2&&s.C.length===2)?u|(1n<<BigInt(j)):u,0n);
 const spike=S.reduce((u,s,j)=>(s.A.length===1||s.C.length===1)?u|(1n<<BigInt(j)):u,0n);
 return {k,states:S.length,rows:table.size,rank:G.size,rr,inconsistent,all:add(all,false),twoTwo:add(sec,false),singleton:add(spike,false)};
}
function total(P){
 const n=P.length*3,R=Array.from({length:n},(_,i)=>[i,(i+1)%n]),F=P.flatMap(q=>[[q[0],q[1]],[q[1],q[2]]]),E=R.concat(F),ports=new Set(P.flatMap(q=>[q[0],q[2]])),r=E.length;
 const S=Array(P.length+1).fill(0);
 const a=new Int8Array(n),b=new Int8Array(n),rem=new Int8Array(n),T=[];
 for(const [i,j]of E){rem[i]++;rem[j]++}
 function Rcs(d){
  if(d===r){
   let k0=0;
   for(let c=0;c<2;c++){
    const D=Array.from({length:n},(_,i)=>i),find=i=>D[i]===i?i:(D[i]=find(D[i]));
    for(let i=0;i<r;i++)if(T[i]===c)D[find(E[i][0])]=find(E[i][1]);
    let all=new Set([...D].map((_,i)=>find(i))),ends=new Set([...ports].filter(i=>(c?b:a)[i]===1).map(find));
    if(ends.size===0?all.size!==1:all.size!==ends.size)return;
    if(!c)k0=ends.size;
   }
   ++S[k0];return;
  }
  const [i,j]=E[d];rem[i]--;rem[j]--;
  for(let c=0;c<(d?2:1);c++){
   const X=c?b:a,Y=c?a:b;X[i]++;X[j]++;
   const g=k=>X[k]<=2&&Math.min(X[k],Y[k])+rem[k]>=(ports.has(k)?1:2);
   if(g(i)&&g(j)){T[d]=c;Rcs(d+1)}
   X[i]--;X[j]--;
  }
  rem[i]++;rem[j]++;
 }
 Rcs(0);
 const cc=[1,1,2,8,48,384,3840];
 return {S,total:S.reduce((v,x,i)=>v+x*cc[i]*cc[P.length-i],0)};
}



function tapRow(k){
 const V=[...Array(2*k).keys()],P=[...Array(k).keys()].map(i=>[2*i,2*i+1]);
 // D=(0,1); I=(2,3), which has untouched red a=2; J=(4,5).
 const h=V.map(()=>-1);
 h[0]=0;h[1]=1;h[3]=1;h[5]=0;for(let i=3;i<k;i++)h[2*i+1]=1;
 const untouched=V.filter(x=>h[x]<0),eligible=[];
 const hubTotal=h.reduce((s,x)=>{if(x>=0)s[x]++;return s},[1,1]);
 function g(P,z){
  let bridges=z,d=[z,z];
  for(const [a,b] of P){
   if(h[a]<0&&h[b]<0)return null;
   if(h[a]>=0)d[h[a]]++;
   if(h[b]>=0)d[h[b]]++;
   if(h[a]>=0&&h[b]>=0){if(h[a]===h[b])return null;bridges++}
  }
  return bridges===1?d:null;
 }
 for(const a of V)for(const b of V)if(a<b&&(a>>1)!==(b>>1)){
  const A=P.filter(([x])=>x!==(a&~1)&&x!==(b&~1));A.push([a^1,b^1]);
  const T=[[a,b]];
  for(const [R,B]of [[T,A],[A,T]]){
   if(R.flat().filter(x=>h[x]<0).join(",")!=="2")continue;
   for(const z of [0,1]){
    const d=g(R,z),f=g(B,1-z);
    if(d&&f&&d.join(",")==="2,1"&&d.every((y,i)=>y+f[i]===hubTotal[i]))eligible.push({a,b,r:R.length,z});
   }
  }
 }
 if(eligible.length!==(k===3?2:1))throw Error("unexpected parity fixture");
 return eligible;
}
const tests=[
 [[2,0,4],[1,7,5],[3,8,6]],
 [[6,1,9],[2,10,0],[3,5,8],[11,7,4]],
 [[10,5,13],[7,1,3],[6,8,14],[12,9,0],[11,2,4]],
].map(P=>total(P));if(tests.map(x=>x.total).join(",")!=="220,3752,85856")throw Error("2adic examples");
const m=[rowProbe(3),rowProbe(4)];if(m.map(x=>x.rank).join(",")!=="30,238"||m.some(x=>x.inconsistent||x.all||x.singleton)||m[1].twoTwo)throw Error("row span");
console.log({m,tests,tap:Array.from({length:16},(_,i)=>i+3).map(tapRow)});
