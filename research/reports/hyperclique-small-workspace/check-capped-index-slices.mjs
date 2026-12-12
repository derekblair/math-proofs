import assert from "node:assert/strict";
assert(4n*19n**5n>25n**5n);
assert(2n**24n>25n**5n);
assert(256>250);
assert(4n*(4n*191n)**3n<(5n*250n)**3n);
assert(6n**3n<2n**8n);
assert(9*3-4*5>5);
assert(5*3<16);
let rng=21;
const rnd=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%23-11;};
const range=n=>Array.from({length:n},(_,i)=>i);
const prod=(ns,cb,p=[])=>ns.length?range(ns[0]).forEach(i=>prod(ns.slice(1),cb,[...p,i])):cb(...p);
let tiles=0,fixtures=0;
for(const a of [1,2,4])for(const b of [1,2,4])for(const c of [1,2,4])for(const cap of [1,2,4]){
 const L=4;
 const mk=(u,v)=>{const A=Array.from({length:L**3*u*v},rnd);return(i,j,k,r,s)=>A[(((i*L+j)*L+k)*u+r)*v+s];};
 const A=mk(a,c),D=mk(c,a),C=mk(b,c),Q=mk(c,b);
 const [aa,bb,cc,dd]=[A,Q,C,D];
 let exact=0,sac=0,sbd=0;
 prod([L,L,L,L,a,b,c,c],(i,j,k,l,u,v,w,z)=>{exact+=aa(i,j,k,u,w)*bb(i,j,l,w,v)*cc(i,k,l,v,z)*dd(j,k,l,z,u);});
 const run=(r,outputs,inners,which)=>{
  let total=0;
  prod([L/r,L/r,L/r,L/r,...outputs],(I,J,K,M,u,v)=>{
   tiles++;
   prod([r,r,r,r],(i0,j0,k0,l0)=>{
    const i=I*r+i0,j=J*r+j0,k=K*r+k0,l=M*r+l0;
    let s=0,t=0;const [P,Q]=inners;
    for(let w=0;w<P;w+=Math.min(P,r))for(let h=w;h<w+Math.min(P,r);h++)
       s+=which?bb(i,j,l,u,h)*cc(i,k,l,h,v):aa(i,j,k,u,h)*bb(i,j,l,h,v);
    for(let w=0;w<Q;w+=Math.min(Q,r))for(let h=w;h<w+Math.min(Q,r);h++)
       t+=which?dd(j,k,l,v,h)*aa(i,j,k,h,u):cc(i,k,l,v,h)*dd(j,k,l,h,u);
    total+=s*t;
   });
  });
  return total;
 };
 sac=run(c,[a,b],[c,c],false);sbd=run(Math.min(Math.max(a,b),cap),[c,c],[b,a],true);
 assert.equal(sac,exact);assert.equal(sbd,exact);fixtures++;
}
console.log({fixtures,tiles});
