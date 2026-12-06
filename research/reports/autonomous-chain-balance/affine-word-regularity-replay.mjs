import assert from 'node:assert/strict';
const abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);assert(b);if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];}
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),neg=([a,b])=>[-a,b],sub=(a,b)=>add(a,neg(b)),mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c);
const mid=(a,b)=>div(add(a,b),q(2)),sign=([a])=>a>0n?1:a<0n?-1:0,cmp=(a,b)=>sign(sub(a,b)),key=x=>x.join("/");
const zero=q(0),one=q(1);
const A={p:[0,0,0,0,1,6,7],a:0,b:5},B={p:[0,0,0,1,3,3,15],a:1,b:6},C={p:[0,0,0,1,6,6,7],a:0,b:3},V={p:[0,0,0],a:0,b:1};
const types=[A,B,C],W=[[1n,1n],[1n,2n]],r=[2n,1n];
function rowMat(v,T){return [v[0]*T[0][0]+v[1]*T[1][0],v[0]*T[0][1]+v[1]*T[1][1]];}
function matVec(T,v){return [T[0][0]*v[0]+T[0][1]*v[1],T[1][0]*v[0]+T[1][1]*v[1]];}
const mat=(A,B)=>A.map(x=>rowMat(x,B));
const dot=([x,y],[u,v])=>x*u+y*v;
function ext(p){
 const out=[];
 function go(m,w){if(w.length===p.length){out.push(w);return;}
  for(let i=0;i<p.length;i++)if(!(m>>i&1)&&(m&p[i])===p[i])go(m|1<<i,w.concat(i));}go(0,[]);return out;
}
function flags(t,f=()=>true){const d=[[0n,0n],[0n,0n]];
 for(const w of ext(t.p))if(f(w))d[+(w[0]===t.a)][+(w.at(-1)===t.b)]++;
 return d;
}
const T=types.map(t=>mat(flags(t),W)), seed=matVec(flags(V),[1n,1n]);
assert.deepEqual(T,[[[244n,312n],[120n,160n]],[[106n,160n],[52n,82n]],[[140n,176n],[72n,84n]]]);
assert.deepEqual(seed,[4n,2n]);assert.notDeepEqual(mat(T[0],T[2]),mat(T[2],T[0]));
const affine=T.map(t=>{const y=matVec(t,r),lam=y[1];assert.equal(y[0],lam*2n);return [q(2n*t[1][1]-t[0][1],2n*lam),q(t[0][1],2n*lam)];});
assert.deepEqual(affine,[[q(1,100),q(39,100)],[q(1,93),q(40,93)],[q(-1,57),q(22,57)]]);
const maps=affine.map(([s,c])=>x=>add(mul(s,x),c));
const E=types.map(t=>{
 const p=t.p, list=[];
 for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)if(!(p[j]>>i&1)){
  list.push({i,j,M:mat(flags(t,w=>w.indexOf(i)<w.indexOf(j)),W)});
 }
 return list;
});
const calc=(f,g,t)=>[sub(q(f[0]),mul(t,q(g[0]))),sub(q(f[1]),mul(t,q(g[1])))];
const Ecolumns=E.map((ls,j)=>ls.map(e=>[q(1,3),q(2,3)].map(t=>calc(matVec(e.M,r),matVec(T[j],r),t))));
const cutCols=[q(1,3),q(2,3)].map(t=>calc([-1n,1n],r,t));
const capCols=[q(1,3),q(2,3),q(6,11),q(31,58)].map(t=>calc([1n,2n],seed,t));
const toAffine=([a,b])=>[a,sub(mul(q(2),b),a)];
const all=Ecolumns.flat(2).concat(cutCols,capCols).map(toAffine);
// Exact forward partition obtained by closing rational cutpoints under backwards substitution.
const set=new Map([["0/1",zero],["1/1",one]]);
function enter(t){if(cmp(t,zero)<0||cmp(t,one)>0||set.has(key(t)))return;set.set(key(t),t);}
all.forEach(([a,b])=>{if(sign(b))enter(div(neg(a),b));});
for(const t of set.values())for(const [s,c] of affine)enter(div(sub(t,c),s));
const cuts=[...set.values()].sort(cmp),samp=[];
for(let j=0;j<cuts.length;j++){samp.push(cuts[j]);if(j+1<cuts.length)samp.push(mid(cuts[j],cuts[j+1]));}
function cell(x){let a=0,b=cuts.length;while(a<b){const m=(a+b)>>1;if(cmp(cuts[m],x)<0)a=m+1;else b=m;}
 if(a<cuts.length&&cmp(cuts[a],x)===0)return 2*a;assert(a>0&&a<cuts.length);return 2*a-1;}
const next=samp.map(x=>maps.map(f=>cell(f(x))));
const truth=(a,x)=>sign(add(a[0],mul(a[1],x)));
const value=(col,state)=>truth(toAffine(col),samp[state]);
const homogeneous=(e,d,t)=>sign(sub(q(e),mul(t,q(d))));
let words=0,checks=0,stateVisits=0,zeroHits=0,literal=0,capChecks=0;
function direct(w,leading,testLiteral=false){
 let s=cell(q(leading[1],dot(leading,r))),pre=[leading],suf=Array(w.length+1);
 suf[w.length]=seed;
 for(let i=w.length-1;i>=0;i--)suf[i]=matVec(T[w[i]],suf[i+1]);
 for(const i of w)pre.push(rowMat(pre.at(-1),T[i]));
 const Z=dot(leading,suf[0]);
 for(let k=0;k<w.length;k++){
   const j=w[k];
   E[j].forEach((e,i)=>[q(1,3),q(2,3)].forEach((t,g)=>{
    assert.equal(value(Ecolumns[j][i][g],s),homogeneous(dot(pre[k],matVec(e.M,suf[k+1])),Z,t));checks++;
   }));
   s=next[s][j];stateVisits++;
   assert.equal(s,cell(q(pre[k+1][1],dot(pre[k+1],r))));
   const cu=dot(pre[k+1],[-suf[k+1][1],suf[k+1][1]]);
   [q(1,3),q(2,3)].forEach((t,i)=>{assert.equal(value(cutCols[i],s),homogeneous(cu,Z,t));checks++;});
 }
 [q(1,3),q(2,3),q(6,11),q(31,58)].forEach((t,i)=>{
   const obs=homogeneous(dot(pre.at(-1),[1n,2n]),Z,t);assert.equal(value(capCols[i],s),obs);if(obs===0)zeroHits++;capChecks++;
 });
 words++;
 if(testLiteral){
   const ps=[],mb=[],l=[];let mark=-1;
   for(const b of [...w.map(i=>types[i]),V]){
     const off=ps.length;mb.push(off);let prefix=(1n<<BigInt(off))-1n;
     for(let i=0;i<b.p.length;i++){let m=prefix|(BigInt(b.p[i])<<BigInt(off));if(i===b.a&&mark>=0)m^=1n<<BigInt(mark);ps.push(m);}
     mark=off+b.b;
   }
   let f=new Map([[0n,1n]]);
   for(let n=0;n<ps.length;n++){
     const nf=new Map();for(const [u,z] of f)for(let i=0;i<ps.length;i++){
       const b=1n<<BigInt(i);
       if((u&b)||(u&ps[i])!==ps[i])continue;
       nf.set(u|b,(nf.get(u|b)??0n)+z);
     }f=nf;
   }
   assert.equal(f.get((1n<<BigInt(ps.length))-1n),Z);literal++;
 }
}
function* enumerate(n,w=[]){if(w.length===n)yield w;else for(const a of [0,1,2])yield* enumerate(n,w.concat(a));}
for(let n=0;n<=7;n++)for(const w of enumerate(n))direct(w,[1n,1n],n<=3);
for(let n=0;n<=180;n++){direct(Array(n).fill(2),[9n,11n]);direct(Array(n).fill(2),[1n,1n]);}
assert(zeroHits>=181);
console.log({words,checks,capChecks,stateVisits,zeroHits,literal,thresholds:cuts.length,cells:samp.length});

// Nonregularity fixture, in the conjugated local coordinate y in [0,1].
const digits=[...Array(14).keys()];
const f=(y,j)=>div(add(mul(q(2),y),q(j)),q(15));
const inv=(y,j)=>div(sub(mul(q(15),y),q(j)),q(2));
function choose(y){for(const j of digits){const p=inv(y,j);if(cmp(p,zero)>=0&&cmp(p,one)<=0)return [p,j];}assert.fail("cover");}
let z=q(1,2), path=[], cutoffs=[];
for(let j=0;j<65;j++){cutoffs.push({z,v:[...path].reverse()});assert.equal(z[1],2n**BigInt(j+1));const [p,a]=choose(z);z=p;path.push(a);}
cutoffs.sort((a,b)=>cmp(a.z,b.z));let distinguish=0,steps=0;
for(let k=0;k+1<cutoffs.length;k++){
 const a=cutoffs[k],b=cutoffs[k+1];let target=mid(a.z,b.z), curr=target,track=[];
 while(true){
    const y=[...track].reverse().reduce(f,q(1,2));
    if(cmp(a.z,y)<0&&cmp(y,b.z)<0){
       assert(cmp(a.v.reduce(f,y),q(1,2))>=0);assert(cmp(b.v.reduce(f,y),q(1,2))<0);
       distinguish++;steps+=track.length;break;
    }
    const [x,d]=choose(curr);curr=x;track.push(d);assert(track.length<=200);
 }
}
console.log({distinguish,steps});
const z2=(a,b,d=1n)=>{
 a=BigInt(a);b=BigInt(b);d=BigInt(d);assert(d);
 if(d<0n){a=-a;b=-b;d=-d;}const h=gcd(gcd(a,b),d);return [a/h,b/h,d/h];
};
const m2=([a,b,d],[c,e,f])=>z2(a*c+2n*b*e,a*e+b*c,d*f);
const a2=([a,b,d],[c,e,f])=>z2(a*f+c*d,b*f+e*d,d*f);
const s2=(a,[c,e,f])=>a2(a,[-c,-e,f]);
function sg2([a,b]){
 if(a===0n)return b<0n?-1:b>0n?1:0;if(b===0n||(a<0n)===(b<0n))return a<0n?-1:1;
 const z=a*a-2n*b*b;return (z>0n?1:-1)*(a<0n?-1:1);
}
const pc=(a,b)=>sg2(s2(a,b));
const betas=[z2(1,1),z2(-3,-2),z2(2,1)];
const slopes=[z2(-1,1),z2(-3,2),z2(2,-1,2)];
const csts=[z2(0,0),z2(1,0,2),z2(1,0,3)];
assert(betas.every((x,i)=>pc(m2(x,slopes[i]),z2(1,0))===0));
const targets=[z2(1,0,3),z2(0,1,3),z2(1,0,2)];
const z00=z2(0,0),z11=z2(1,0);
const cset=new Map();
function clip(y){if(pc(y,z00)<0||pc(y,z11)>0||cset.has(key(y)))return;cset.set(key(y),y);}
[z00,z11,...targets].forEach(clip);
for(const t of cset.values()){
  assert(cset.size<10000);betas.forEach((b,i)=>clip(m2(b,s2(t,csts[i]))));
}
const cut2=[...cset.values()].sort(pc),sam2=[];
for(let i=0;i<cut2.length;i++){sam2.push(cut2[i]);if(i+1<cut2.length)sam2.push(m2(z2(1,0,2),a2(cut2[i],cut2[i+1])));}
const ci2=x=>{let i=cut2.findIndex(y=>pc(y,x)>=0);assert(i>=0);return 2*i-(pc(cut2[i],x)===0?0:1);};
const step2=(x,i)=>a2(m2(x,slopes[i]),csts[i]);
const go2=sam2.map(x=>betas.map((_,i)=>ci2(step2(x,i))));
let pisot=0,pisotWords=0;
for(let n=0;n<=8;n++)for(const w of enumerate(n)){
 let x=z2(1,0,3),st=ci2(x);pisotWords++;
 for(const i of w){x=step2(x,i);st=go2[st][i];assert.equal(st,ci2(x));}
 for(const t of targets){assert.equal(pc(sam2[st],t),pc(x,t));pisot++;}
}
console.log({pisot,pisotWords,pisotCuts:cut2.length});