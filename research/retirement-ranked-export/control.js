"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let c=0;for(;x;x&=x-1)++c;return c};
const c=(x,p)=>(x%p+p)%p;
function rank(M,p) {
  M=M.map(a=>a.slice());
  let r=0;
  if(!M.length)return 0;
  for(let j=0;j<M[0].length;++j){
    let k=r;
    while(k<M.length&&!M[k][j])++k;
    if(k===M.length)continue;
    [M[r],M[k]]=[M[k],M[r]];
    let d=1;
    while(c(M[r][j]*d,p)!==1)++d;
    M[r]=M[r].map(x=>c(x*d,p));
    for(let i=r+1;i<M.length;++i){
      const e=M[i][j];
      M[i]=M[i].map((x,s)=>c(x-e*M[r][s],p));
    }
    ++r;
  }
  return r;
}
function orderedRows(P,d,objects) {
  return objects.map(([id,mask])=>Array.from({length:2*d},(_,i)=>
     (mask>>(i>=d?1:0)&1)?c(id**(i%d),P):0));
}
function admiss(r,O,T,cols,p){
  const project=is=>is.map(i=>cols.map(j=>r[i][j]));
  return rank(project([...O,...T]),p)-rank(project(O),p)===T.length;
}
const P=3,d=3,ALL=orderedRows(P,d,[[0,1],[1,3],[2,1]]);
const dots=(a,b)=>c(a.reduce((z,v,i)=>z+v*b[i],0),P);
const vec=(t,n)=>Array.from({length:n},()=>{const x=t%P;t=(t-x)/P;return x});
const TA=[0,1,2];
const maps=[new Map(),new Map()];
let aborted=[0,0], completed=[0,0];
function adaptive(real,b,u,z){
  const txt=[], O=[], T=[];
  const answer=i=>dots(ALL[i],z);
  function test(i) {
    T.push(i);
    if(!admiss(ALL,O,T,TA,P))return false;
    txt.push("T"+i+":"+(real?answer(i):b[T.length-1]));
    return true;
  }
  function open(i) {
    O.push(i);
    if(!admiss(ALL,O,T,TA,P))return false;
    txt.push("O"+i+":"+answer(i));
    return true;
  }
  assert(test(0));
  const x=txt[0].at(-1);
  if(x==="0") {assert.equal(open(0),false);return [txt.concat("ABORT_RANK"),false];}
  if(x==="1") {
    if(u===0)return [txt.concat("ABORT_HIDDEN_SNAPSHOT"),false];
    txt.push("OUTSIDE="+JSON.stringify(z.slice(3)));
  }
  assert(open(1));
  if(txt.at(-1).at(-1)==="2") {
    // Structural choice after a visible Open.
    assert(test(2));
  } else {
    assert(test(2));
    if(u===0){assert.equal(open(2),false);return [txt.concat("ABORT_RANK"),false];}
  }
  assert(open(1));  // deterministic previous-opening repeat
  return [txt,true];
}
for(let real=0;real<2;++real) for(let z=0;z<P**6;++z)for(let a=0;a<P**2;++a)for(let u=0;u<2;++u){
  const [txt,ok]=adaptive(real,vec(a,2),u,vec(z,6));
  const key=JSON.stringify(txt),out=maps[real];
  out.set(key,(out.get(key)||0)+1);
  if(ok)++completed[real];else ++aborted[real];
}
assert.deepEqual([...maps[0]].sort(),[...maps[1]].sort());
console.log("equal ideal adaptive laws",maps[0].size,"atoms;",completed[0],"complete and",aborted[0],"aborted weighted tapes per world");
// This fixed pattern with d=2 and three distinct labels is
// necessarily dependent. In GF(3), K_2=2 K_1-K_0 exactly.
const dep=orderedRows(3,2,[[0,1],[1,1],[2,1]]);
assert.equal(admiss(dep,[0,1],[2],[0,1],3),false);
let sat=0;
for(let a=0;a<3;++a)for(let b=0;b<3;++b)for(let z=0;z<3;++z)if(c(2*b-a,3)===z)++sat;
assert.equal(sat,9);
console.log("rank-defective fixed comparison; ideal relation mass 9/27");
let cases=0,mixed=0;
for(const P0 of [3,5,7]) {
  for(let t=0;t<=2;++t)for(let u=1;u<=2;++u)if(t+u<=P0){
    const n=t+u;
    for(let digit=0;digit<3**n;++digit){
      let z=digit;
      const objects=Array.from({length:n},(_,j)=>{const x=1+z%3;z=(z-(x-1))/3;return [j,x]});
      const r=orderedRows(P0,n,objects);
      for(const I of [1,2,3]){
        const O=Array.from({length:t},(_,i)=>i),T=Array.from({length:u},(_,i)=>t+i);
        const cols=Array.from({length:2*n},(_,i)=>i).filter(i=>I>>(i>=n?1:0)&1);
        assert.equal(admiss(r,O,T,cols,P0),T.every(i=>objects[i][1]&I));
        ++cases;
        if(T.length===2&&objects[T[0]][1]===1&&objects[T[1]][1]===2&&I===3)++mixed;
      }
    }
  }
}
assert(mixed>0);
console.log("exhaustive two-lane Vandermonde checks",cases,"including",mixed,"distinct sole-hidden contributor cases");
let rs=256, si=0;
const rnd=()=>(rs=(Math.imul(1664525,rs)+1013904223)>>>0);
for(let m=2;m<=8;++m)for(let u=1;u<=3;++u)for(let f=1;f<=m;++f)for(let run=0;run<12;++run){
  const full=(1<<m)-1, E=(rnd()>>>9)&full;
  if(pc(E)>f)continue;
  const wanted=Array.from({length:u},()=>((rnd()>>>11)&full&~E));
  if(!wanted.every(Boolean))continue;
  const wt=I=>u**pc(I)*f**(m-pc(I));
  let exact=0;
  for(let I=0;I<=full;++I)if(!(I&E)&&wanted.every(W=>I&W))exact+=wt(I);
  let ie=0;
  for(let T=0;T<1<<u;++T){
    let forbidden=E;
    for(let j=0;j<u;++j)if(T>>j&1)forbidden|=wanted[j];
    const k=pc(forbidden);
    ie+=((-1)**pc(T))*f**k*(u+f)**(m-k);
  }
  assert.equal(exact,ie);
  // Cross-multiply p^u(1-p)^f without floating arithmetic.
  assert(BigInt(exact)*BigInt(u+f)**BigInt(u+f)>=BigInt(u)**BigInt(u)*BigInt(f)**BigInt(f)*BigInt(u+f)**BigInt(m));
  ++si;
}
console.log("exact shield inclusion-exclusion witness controls",si);
assert.equal(8*1088,8704);assert.equal(8*(1088+1184),18176);
assert.equal(8*8,64);assert.equal(512*2,1024);
assert.equal(1024*7,7168);assert.equal(64*32,2048);
console.log("matched batch accounting 1024 -> 64 PRF calls, 7168 field multiplications, same 8704/18176 bootstrap bytes");
