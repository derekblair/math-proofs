"use strict";
function close(pre){
 let P=pre.slice();
 for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)if(P[j]>>i&1)P[j]|=P[i];
 return P;
}
function covers(P){
 const E=[];
 for(let u=0;u<P.length;u++)for(let v=0;v<P.length;v++)if(P[v]>>u&1&&!P.some((_,w)=>P[v]>>w&1&&P[w]>>u&1))E.push([u,v]);
 return E;
}
function explicit(Q,parts){
 const N=parts.reduce((a,b)=>a+b.length,0);let P=Array(N).fill(0),offs=[],s=0;
 for(let i=0;i<parts.length;i++){offs.push(s);s+=parts[i].length;}
 for(let i=0;i<parts.length;i++)for(let j=0;j<parts[i].length;j++){
   const idx=offs[i]+j;P[idx]=parts[i][j]<<offs[i];
   for(let v=0;v<parts.length;v++)if(Q[i]>>v&1)P[idx]|=((1<<parts[v].length)-1)<<offs[v];
 }
 return P;
}
const pop=x=>{let q=0;for(;x;x&=x-1)q++;return q;};
const min=x=>31-Math.clz32(x&-x),max=x=>31-Math.clz32(x);
const K=3;
function blank(){return Array.from({length:K+1},(_,i)=>Array(i?1<<(i-1):0).fill(0n));}
function leaf(n){
 let D=blank(),a=1n;
 for(let k=1;k<=K;k++){
  if(k>n)a=0n;else if(k>1)a=a*BigInt(n-k+1)/BigInt(k-1);
  D[k][0]=a;
 }
 return D;
}
let validMasks=0;
function viaModules(Q,D){
 let B=blank(),q=Q.length,E=covers(Q),M=Array(q);
 for(let k=1;k<=K;k++) {
  function masks(i,U,C){
   if(i<q){for(let s=1;s<1<<k;s++)if(D[i][pop(s)][0]){
    M[i]=s;masks(i+1,U|s,C+pop(s));
   }return;}
   if(U!==(1<<k)-1)return;
   let I=0,O=0;
   for(const [v,w] of E){
    const p=max(M[v]),r=min(M[w]);
    if(p>r)return;
    if(p===r){
      if(O>>v&1||I>>w&1)return;O|=1<<v;I|=1<<w;C--;
    }
   }
   if(C!==k)return;
   validMasks++;
   let forbidden=0;
   for(const [v,w] of E){const p=max(M[v]),r=min(M[w]);
     if(r===p+1&&!(O>>v&1)&&!(I>>w&1))forbidden|=1<<p;
   }
   for(let T=0;T<B[k].length;T++)if(!(T&forbidden)){
     let z=1n;
     for(let v=0;v<q;v++){
      let a=Array.from({length:k},(_,i)=>i).filter(j=>M[v]>>j&1), t=0;
      for(let j=0;j+1<a.length;j++)if(a[j]+1===a[j+1]&&(T>>a[j]&1))t|=1<<j;
      z*=D[v][a.length][t];
     }
     B[k][T]+=z;
   }
  }
  masks(0,0,0);
 }
 return B;
}
let totalOrders=0;
function literal(P){
 const n=P.length,A=blank(),G=(1<<n)-1, cuts=Array.from({length:K+1},()=>[]);
 for(let m=0;m<1<<(n-1);m++)if(pop(m)<K)cuts[pop(m)+1].push(m);
 function ext(S,last,J){
  if(S===G){
   totalOrders++;
   for(let k=1;k<=K;k++)for(const M of cuts[k])if(!(J&~M)){
    let F=0,t=0;
    for(let j=0;j<n-1;j++)if(M>>j&1){if(J>>j&1)F|=1<<t;t++;}
    for(let R=F;;R=(R-1)&F){A[k][R]++;if(!R)break;}
   }
   return;
  }
  const t=pop(S)-1;
  for(let v=0;v<n;v++)if(!(S>>v&1)&&(S&P[v])===P[v]){
   let next=S|1<<v;ext(next,v,last<0||P[v]>>last&1?J:J|1<<t);
  }
 }
 ext(0,-1,0);return A;
}
const blankPoly=k=>Array(k+1).fill(0n);
let fastJoins=0;
function convolution(A,B,d,k){
 let N=1<<d;
 function lift(X){
   let U=Array.from({length:d+1},()=>Array.from({length:N},()=>blankPoly(k)));
   for(const [m,z] of X)U[pop(m)][m]=z.slice();
   for(let u=0;u<d;u++)for(let m=0;m<N;m++)if(m>>u&1){
    let s=m^(1<<u);for(let a=0;a<=d;a++)for(let p=0;p<=k;p++)U[a][m][p]+=U[a][s][p];
   }
   return U;
 }
 let L=lift(A),R=lift(B),C=Array.from({length:d+1},()=>Array.from({length:N},()=>blankPoly(k)));
 for(let r=0;r<=d;r++)for(let m=0;m<N;m++)for(let a=0;a<=r;a++)for(let p=0;p<=k;p++)if(L[a][m][p])
   for(let q=0;p+q<=k;q++)C[r][m][p+q]+=L[a][m][p]*R[r-a][m][q];
 for(let v=0;v<d;v++)for(let m=0;m<N;m++)if(m>>v&1){
   let s=m^(1<<v);for(let a=0;a<=d;a++)for(let p=0;p<=k;p++)C[a][m][p]-=C[a][s][p];
 }
 fastJoins++;
 let O=new Map;for(let m=0;m<N;m++)if(C[pop(m)][m].some(v=>v!==0n))O.set(m,C[pop(m)][m]);return O;
}
function makeT(q,E,join){
 const B=Array.from({length:q},(_,i)=>i);
 const start=()=>B.reduce((a,_,i)=>({k:'iv',B:B.slice(0,i+1),a}),{k:'leaf',B:[]});
 const br=p=>E.reduce((a,_,e)=>!join||e%2===p?{k:'e',B,a,e}:a,start());
 let T=join?{k:'j',B,a:br(0),b:br(1)}:br(0);
 for(let i=q-1;i>=0;i--)T={k:'fv',B:B.slice(0,i),a:T};
 return T;
}
function childTarget(m,T,k){
 const a=Array.from({length:k},(_,i)=>i).filter(j=>m>>j&1);
 let z=0;for(let j=0;j+1<a.length;j++)if(a[j]+1===a[j+1]&&(T>>a[j]&1))z|=1<<j;
 return z;
}
function compressMask(m,p){
 let z=0;p.forEach((i,j)=>{if(m>>i&1)z|=1<<j;});return z;
}
function expandMask(m,p){
 let z=0;p.forEach((i,j)=>{if(m>>j&1)z|=1<<i;});return z;
}
function tables(T,E,D,allow,k,req){
  function solve(x){
    const B=x.B, S=new Map;
    function put(m,G,Z,U,weight=1n,shift=0){
      if(shift>k||!weight||!U.slice(0,k+1-shift).some(z=>z!==0n))return;
      if(Z&~G)throw Error("actual not subset of final");
      const key=String(m)+';'+G;
      if(!S.has(key))S.set(key,{m,G,v:new Map});
      const V=S.get(key).v;
      if(!V.has(Z))V.set(Z,blankPoly(k));let P=V.get(Z);
      for(let r=0;r+shift<=k;r++)P[r+shift]+=U[r]*weight;
    }
    if(x.k==='leaf'){let a=blankPoly(k);a[0]=1n;put([],0,0,a);return S;}
    const A=solve(x.a);
    if(x.k==='j'){
      const Y=solve(x.b);
      for(const [s,a] of A)if(Y.has(s)){
        const p=Array.from({length:2*B.length},(_,i)=>i).filter(i=>a.G>>i&1);
        const make=V=>new Map([...V].map(([z,P])=>[compressMask(z,p),P]));
        for(const [z,P] of convolution(make(a.v),make(Y.get(s).v),p.length,k))
          put(a.m,a.G,expandMask(z,p),P);
      }
      return S;
    }
    for(const a of A.values())for(const [z,P] of a.v){
      if(x.k==='iv'){
        const v=B.at(-1),off=2*(B.length-1);
        for(let m=1;m<1<<k;m++)if((m&~allow)===0&&D[v][pop(m)]?.[childTarget(m,req,k)])
          for(let G=0;G<4;G++)put([...a.m,m],a.G|(G<<off),z,P);
      }else if(x.k==='fv'){
        const i=B.length,v=x.a.B[i],m=a.m[i],g=a.G>>(2*i)&3,act=z>>(2*i)&3;
        if(g===act){
          const keep=(1<<(2*i))-1, w=D[v][pop(m)]?.[childTarget(m,req,k)]??0n;
          put(a.m.slice(0,-1),a.G&keep,z&keep,P,w,pop(m)-(g>>1));
        }
      }else if(x.k==='e'){
        const [u,v]=E[x.e],p=max(a.m[u]),q=min(a.m[v]),out=1<<(2*u+1),inn=1<<(2*v),bits=inn|out;
        if(p<q&&(p+1!==q||!(req>>p&1)||(a.G&bits)))put(a.m,a.G,z,P);
        if(p===q&&!(z&bits)&&(a.G&bits)===bits)put(a.m,a.G,z|bits,P);
      }
    }
    return S;
  }
  return solve(T).get(';0')?.v.get(0)?.[k]??0n;
}
function actualTD(Q,D,join){
 const E=covers(Q),tree=makeT(Q.length,E,join),V=blank();
 for(let k=1;k<=K;k++)for(let req=0;req<V[k].length;req++)
    for(let A=0;A<1<<k;A++)
      V[k][req]+=((k-pop(A))%2?-1n:1n)*tables(tree,E,D,A,k,req);
 return V;
}
let seed=67233, runs=0, profiles=0,maxN=0;
function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%m;}
function gen(d,join){
 if(!d||rng(4)===0){const n=1+rng(2);return {P:Array.from({length:n},(_,i)=>(1<<i)-1),D:leaf(n)};}
 const q=2+rng(2),Q=Array(q).fill(0);
 for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)if(rng(3)===0)Q[j]|=1<<i;
 const children=Array.from({length:q},()=>gen(d-1,join)), P=explicit(close(Q),children.map(x=>x.P));
 const D=actualTD(close(Q),children.map(x=>x.D),join), L=literal(P);
 for(let k=1;k<=K;k++)for(let t=0;t<L[k].length;t++){
  if(D[k][t]!==L[k][t])throw Error(JSON.stringify({Q,P,k,t,D:String(D[k][t]),L:String(L[k][t])}));
  profiles++;
 }
 runs++;maxN=Math.max(maxN,P.length);
 return {P,D};
}
for(let i=0;i<75;i++)gen(i<67?1:2,i%3===0);
const Qt=[0,1,0], D=[leaf(1),leaf(1),leaf(1)], E=covers(Qt), tree=makeT(3,E,true);
const a=tables(tree,E,D,0b101,3,0b001),b=tables(tree,E,D,0b011,3,0b001);
if(a<=b)throw Error("literal IE coordinate gap");
console.log(JSON.stringify({runs,profiles,totalOrders,maxN,fastJoins,sparseUniverse:String(a),adjacentUniverse:String(b)}));
