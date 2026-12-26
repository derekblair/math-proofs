'use strict';
const Q=(p,q=1n)=>[BigInt(p),BigInt(q)], cmp=([a,b],[c,d])=>a*d-c*b, evalf=([a,b,c,d],[p,q])=>[a*p+b*q,c*p+d*q];
const lt=(a,b)=>cmp(a,b)<0n, one=Q(1), zero=Q(0);
function envelopes(edges,seeds,T){
 let X=seeds.map(q=>[q,q]);
 for(let t=0;t<T;t++){
   const Y=seeds.map(q=>[q,q]);
   for(const {p,q,m} of edges)for(const v of X[p]){
     const z=evalf(m,v);
     if(lt(z,Y[q][0]))Y[q][0]=z;
     if(lt(Y[q][1],z))Y[q][1]=z;
   }
   X=Y;
 }
 return X;
}
function g([a,b,c,d],[p,q],[r,s]){
 return [a*q*s+b*p*s+c*q*r+d*p*r,q*s];
}
const abs=x=>x<0n?-x:x;
function exactSigns(L,R,co,leftState,rightState){
 let s=Math.max(L.seeds.length,R.seeds.length);
 const M=[2n,...L.seeds.flat(),...R.seeds.flat(),...L.edges.flatMap(x=>x.m),...R.edges.flatMap(x=>x.m)].reduce((m,a)=>a>m?a:m,1n);
 const G=co.reduce((m,a)=>abs(a)>m?abs(a):m,1n);
 const H=(4n*M)**BigInt(12*s+12);
 const gapDen=H**2n*(16n*G*H**4n)**3n;
 let T=0,den=1n;while(den<=8n*G*gapDen){den*=4n;T+=2;}
 const X=envelopes(L.edges,L.seeds,T)[leftState],Y=envelopes(R.edges,R.seeds,T)[rightState];
 const err=Q(4n*G,den);
 return X.flatMap(a=>Y.map(b=>{const x=g(co,a,b);
   if(!lt(err,Q(abs(x[0]),x[1])))return 0;
   return x[0]<0n?-1:1;
 }));
}
let seed=1329642,r=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
const fib=[0n,1n,1n,1n], square=[1n,1n,1n,2n];
const E={edges:[{p:0,q:0,m:square}],seeds:[Q(1,2)]};
const A={edges:[{p:0,q:0,m:fib}],seeds:[Q(1,2)]};
if(JSON.stringify(exactSigns(E,E,[2n,-1n,-1n,-2n],0,0))!=="[1,1,1,0]")throw Error('irrational zero corner');
if(JSON.stringify(exactSigns(A,A,[2n,-1n,-1n,-2n],0,0))!=="[1,1,1,-1]")throw Error('rational signs');
for(const eps of [-1n,0n,1n]){
 const n=1n<<212n;
 const C=[2n*n+eps,-n,-n,-2n*n];
 if(exactSigns(E,E,C,0,0).at(-1)!==Number(eps))throw Error('infinitesimal sign');
}
function fresh(s){
 const edges=[];
 for(let i=0;i<s;i++)for(let j=0;j<s;j++)for(let z=0;z<1+r(3);z++)if(r(2)){
   const u=BigInt(1+r(19)),v=BigInt(r(20)),w=BigInt(r(20)),x=BigInt(r(20)),T=u+v+w+x;
   edges.push({p:i,q:j,m:r(4)?[u,u+w,u+v,T]:fib});
 }
 return {edges,seeds:Array.from({length:s},()=>Q(r(20),20))};
}
let long=0, finite=0,cyclic=0,exactFinite=0;
for(let trial=0;trial<420;trial++){
 const s=1+r(6),A=fresh(s);
 if(trial%2===0)A.edges=A.edges.filter(e=>e.p<e.q);
 else cyclic++;
 const T=36,B=envelopes(A.edges,A.seeds,T),den=4n**BigInt(T/2),err=Q(1n,den);
 const E=(v)=>[v[0]*den-v[1],v[1]*den], F=(v)=>[v[0]*den+v[1],v[1]*den];
 if(trial%2===0){
   const get=u=>A.edges.filter(e=>e.p===u), sets=A.seeds.map(x=>[x]);
   for(let i=0;i<s;i++)for(const {q,m} of get(i))for(const x of sets[i])sets[q].push(evalf(m,x));
   for(let i=0;i<s;i++){
     sets[i].sort((a,b)=>lt(a,b)?-1:lt(b,a)?1:0);finite+=sets[i].length;
     if(cmp(sets[i][0],B[i][0])||cmp(sets[i].at(-1),B[i][1]))throw Error('acyclic literal');
   }
   if(trial<100){
     const a=r(s),b=r(s),co=Array.from({length:4},()=>BigInt(r(201)-100));
     const sx=sets[a],sy=sets[b],want=[sx[0],sx.at(-1)].flatMap(x=>[sy[0],sy.at(-1)].map(y=>{const i=g(co,x,y)[0];return i===0n?0:i<0n?-1:1}));
     if(JSON.stringify(want)!==JSON.stringify(exactSigns(A,A,co,a,b)))throw Error('exact signed');
     exactFinite+=4;
   }
 }else{
   for(let a=0;a<25;a++){
     let i=r(s),x=A.seeds[i];
     for(let t=0;t<60;t++){
       const f=A.edges.filter(e=>e.p===i);if(f.length){
          const e=f[r(f.length)];i=e.q;x=evalf(e.m,x);
       }
       if(lt(x,E(B[i][0]))||lt(F(B[i][1]),x))throw Error('cyclic envelope');
       long++;
     }
   }
 }
}
console.log({automata:420,finite,cyclic,long,exactFinite,irrationalAndTinyGap:5});
