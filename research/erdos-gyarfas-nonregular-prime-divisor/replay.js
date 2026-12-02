"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");

const bases={};
for(const v of ["t1:2:2","t2:2:2","t1:2:3","t2:2:4","t1:3:6","t2:2:5","t1:4:4","t2:3:3"]){
 const lengths=v.slice(1).split(":").map(Number),E=[];let n=2;
 lengths.forEach((L,i)=>{
  let u=0;for(let k=1;k<L;k++){E.push([u,n,0,0]);u=n++;}E.push([u,1,Number(i===1),Number(i===2)]);
 });
 bases[v]=[n,E.map(([a,b,x,y])=>[a,b,x?0:y?1:-1])];
}
for(const v of ["b1:3:3","b3:4:4"]){
 const [bridge,a,b]=v.slice(1).split(":").map(Number);let n=2;const E=[];
 for(const [base,L,x,y] of [[0,a,1,0],[1,b,0,1]]){
  let u=base;for(let k=1;k<L;k++){E.push([u,n,0,0]);u=n++;}E.push([u,base,x,y]);
 }
 let u=0;for(let k=1;k<bridge;k++){E.push([u,n,0,0]);u=n++;}E.push([u,1,0,0]);
 bases[v]=[n,E.map(([a,b,x,y])=>[a,b,x?0:y?1:-1])];
}
const templates={
 ladder:[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]],
 barbell1:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,4,-1]],
 barbell2:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,8,-1],[4,8,-1]]
};
for(const [name,[_n,E]] of Object.entries(bases))templates[name]=E;

const U = [
  ...JSON.parse(fs.readFileSync(process.argv[2], "utf8")),
  ...JSON.parse(fs.readFileSync(process.argv[3], "utf8"))
].filter(r=>r.m===0);
assert.equal(Object.keys(templates).length,13);
assert.equal(U.length,13);
const gcd = (a,b) => b ? gcd(b,a%b) : a;
const reduced = (a,b) => {const g=gcd(Math.abs(a),Math.abs(b));const s=b<0?-1:1;return (s*a/g)+"/"+(s*b/g);};
const finitePrimes = Array.from({length:40},(_,i)=>11+i).filter(p=>Array.from({length:p-2},(_,i)=>i+2).every(d=>p%d));
assert.deepEqual(finitePrimes,[11,13,17,19,23,29,31,37,41,43,47]);
for (const {name,W} of U) {
  const E=templates[name], Q=[];
  assert(W.length===32 || W.length===64);
  let a=0,b=0,r=0;
  for(let i=0;i<W.length;i++) {
    const u=W[i],v=W[(i+1)%W.length];
    Q.push([u,a,b,r]);
    const e=E.find(([x,y])=>x===u&&y===v||x===v&&y===u);
    assert(e);
    // r=2*(lower off-diagonal tensor entry)-ab. Both generator edges
    // have log-central coordinate zero. Multiply by the commutator form.
    const sign=e[0]===u?1:-1;
    if(e[2]===0) {r+=b*sign;a+=sign;}
    if(e[2]===1) {r-=a*sign;b+=sign;}
  }
  assert.deepEqual([a,b,r],[0,0,0]);
  const D=[];
  for(let j=0;j<Q.length;j++)for(let i=0;i<j;i++){
    const [u,x,y,z]=Q[i], [v,X,Y,Z]=Q[j];
    if(u!==v)continue;
    const dx=x-X,dy=y-Y,dz=z-Z-y*X+x*Y;
    assert(Math.abs(dx)<=5&&Math.abs(dy)<=5);
    if(dx===0&&dy===0){assert(dz!==0&&Math.abs(dz)<=10);continue;}
    const k=gcd(Math.abs(dx),Math.abs(dy))*(dx<0||dx===0&&dy<0?-1:1);
    D.push({a:dx/k,b:dy/k,n:dz,k});
  }
  const mux=(p)=>{
    const A=new Map();
    const mod=x=>((x%p)+p)%p;
    for(const d of D){
      const line=d.a+","+d.b;
      let outer=line, value=reduced(d.n,d.k);
      if(p) {
        const inv=x=>{for(let c=1;c<p;c++)if(mod(c*x)===1)return c;throw Error("zero in inverse");};
        outer=mod(d.a)===0?"inf":String(mod(d.b*inv(d.a)));
        value=String(mod(d.n*inv(d.k)));
      }
      if(!A.has(outer))A.set(outer,new Set());
      A.get(outer).add(line+":"+value);
    }
    return Math.max(...Array.from(A.values(),s=>s.size));
  };
  const finite=finitePrimes.map(p=>{const max=mux(p);assert(max<=9&&max<p);return max;});
  const rational=mux(0);assert(rational<=9);
  console.log(JSON.stringify({name, rational, finite}));
}
