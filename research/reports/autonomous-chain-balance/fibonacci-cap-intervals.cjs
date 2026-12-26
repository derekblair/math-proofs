
const cmp=([a,b],[c,d])=>Math.sign(a*d-b*c);
function cover(clauses){
 const I=[];for(const Q of clauses){let l=[0,1],r=[1,1];for(const [A,B] of Q){if(!B){if(A<0){l=[1,1];r=[0,1];break}continue}
 if(B>0){const q=[-A,B];if(cmp(q,l)>0)l=q}else{const q=[A,-B];if(cmp(q,r)<0)r=q}}
 if(cmp(l,r)<=0)I.push([l,r]);}
 I.sort(([l],[r])=>cmp(l,r));let t=[0,1];for(const [l,r] of I){if(cmp(l,t)>0)return false;if(cmp(r,t)>0)t=r;}return cmp(t,[1,1])>=0;
}

const assert=(x)=>{if(!x)throw Error("failed check")};
const sign=(A,B)=>{if(!A||!B||Math.sign(A)===Math.sign(B))return Math.sign(A||B);const g=A*A-A*B-B*B;assert(g!==0);return Math.sign(A)*Math.sign(g)};
function census(nmax=7){const out=[];for(let n=1;n<=nmax;n++){const pre=Array(n).fill(0),all=(1<<n)-1;let total=0,ports=0,eligible=0,fail=0,eq=0;const hist={};let uniform=0;const misses=[];
function visit(k){if(k<n){for(let I=0;I<1<<k;I++){let okay=true;for(let c=I;c;c&=c-1){const i=31-Math.clz32(c&-c);if(pre[i]&~I){okay=false;break}}if(okay){pre[k]=I;visit(k+1)}}return}
total++;const F=new Float64Array(1<<n);F[all]=1;const W=new Float64Array(1<<n);W[0]=1;for(let I=all-1;I>=0;I--)for(let c=all^I;c;c&=c-1){const b=c&-c,i=31-Math.clz32(b);if(!(pre[i]&~I))F[I]+=F[I|b]}const E=F[0];
const C=new Float64Array(n*n);for(let I=0;I<all;I++)if(W[I])for(let c=all^I;c;c&=c-1){const b=c&-c,i=31-Math.clz32(b);if(!(pre[i]&~I)){W[I|b]+=W[I];const w=W[I]*F[I|b];for(let d=(all^I)^b;d;d&=d-1)C[i*n+31-Math.clz32(d&-d)]+=w}}
assert(W[all]===E);const hasSucc=pre.reduce((a,b)=>a|b,0);
for(let a=0;a<n;a++)if(!(hasSucc>>a&1)){ports++;const mask=all^(1<<a),e=W[mask];const critical=sign(2*e,e-E)>0&&sign(E,-2*e)>0;if(critical)eligible++;const clauses=[[[ -2*e,E-e]],[[e,-2*E-e]],[[4*e-3*E,2*e-2*E]]];
const L=new Float64Array(n*n),G=new Float64Array(1<<n);G[mask]=1;
for(let I=mask-1;I>=0;I--)if(!(I&~mask))for(let c=mask^I;c;c&=c-1){const b=c&-c,i=31-Math.clz32(b);if(!(pre[i]&~I))G[I]+=G[I|b]}
assert(G[0]===e);
for(let I=0;I<mask;I++)if(W[I]&&!(I&~mask))for(let c=mask^I;c;c&=c-1){const b=c&-c,i=31-Math.clz32(b);if(!(pre[i]&~I)){const w=W[I]*G[I|b];for(let d=(mask^I)^b;d;d&=d-1)L[i*n+31-Math.clz32(d&-d)]+=w;}}
for(let i=0;i<n;i++)if(i!==a)L[i*n+a]=e;
let witnesses=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++) {assert(L[i*n+j]+L[j*n+i]===e);assert(C[i*n+j]+C[j*n+i]===E);const a1=3*C[i*n+j]-E,b1=3*L[i*n+j]-e,a2=2*E-3*C[i*n+j],b2=2*e-3*L[i*n+j];clauses.push([[3*a1+2*b1,2*a1+b1],[3*a2+2*b2,2*a2+b2]]);const lo=sign(3*C[i*n+j]-E,3*L[i*n+j]-e),hi=sign(2*E-3*C[i*n+j],2*e-3*L[i*n+j]);if(lo>=0&&hi>=0){witnesses++;if(!lo||!hi)eq++}}
if(cover(clauses))uniform++;else if(misses.length<15)misses.push({pre:[...pre],a,E,e});if(critical){if(!witnesses)fail++;hist[witnesses]=(hist[witnesses]||0)+1;}
}}
visit(0);out.push({n,total,ports,eligible,fail,eq,hist,uniform,misses});}return out}

const FIB={pre:[0,0,1],l:0,r:2}; // a,z,b; a<b
function exts(pre){
 const all=(1<<pre.length)-1,out=[];
 function go(I,x){if(I===all){out.push(x);return}
 for(let j=0;j<pre.length;j++)if(!(I>>j&1)&&!(pre[j]&~I))go(I|(1<<j),[...x,j]);}
 go(0,[]);return out;
}
function validate(){
 const caps=[{pre:[0],l:0,r:0},{pre:[0,0],l:0,r:1},FIB,{pre:[0,1,0,1],l:0,r:1},{pre:[0,0,0,2,4],l:1,r:3}];
 let fixtures=0,queries=0,extensions=0;
 for(const A of caps)for(const B of caps)for(let m=0;m<5;m++){
  const seq=[A,...Array(m).fill(FIB),B],starts=[0];
  for(const K of seq)starts.push(starts.at(-1)+K.pre.length);
  const masked=seq.map(K=>exts(K.pre));const n=starts.at(-1),pre=Array(n).fill(0);
  for(let i=0;i<seq.length;i++)for(let j=0;j<seq[i].pre.length;j++){
   let p=seq[i].pre[j]<<starts[i];
   for(let b=0;b<i;b++)for(let x=0;x<seq[b].pre.length;x++)
    if(!(b+1===i&&x===seq[b].r&&j===seq[i].l))p|=1<<(starts[b]+x);
   pre[starts[i]+j]=p;
  }
  const freq=(W)=>{const N=Array(n*n).fill(0);for(const x of W)for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)N[n*x[u]+x[v]]++;return N};
  const actual=exts(pre),answer=[],set=new Set();
  function expand(i,w){
   if(i===seq.length){const J=[];for(let j=0;j+1<i;j++)if(w[starts[j+1]-1]===starts[j]+seq[j].r&&w[starts[j+1]]===starts[j+1]+seq[j+1].l)J.push(starts[j+1]);for(let s=0;s<1<<J.length;s++){const x=[...w];let last=-2,yes=true;for(let k=0;k<J.length;k++)if(s>>k&1){const t=J[k];if(t===last+1){yes=false;break}last=t;[x[t-1],x[t]]=[x[t],x[t-1]]}if(yes){assert(!set.has(x.join(",")));set.add(x.join(","));answer.push(x)}}return;}
   for(const ext of masked[i])expand(i+1,w.concat(ext.map(x=>x+starts[i])));
  }
  expand(0,[]);
  assert(actual.length===answer.length);for(const x of actual)assert(set.has(x.join(",")));
  const af=freq(actual),bf=freq(answer);for(let j=0;j<af.length;j++){assert(af[j]===bf[j]);queries++}
  const Z=seq.map((K,i)=>{const E=masked[i],a=E.filter(x=>x[0]===K.l).length,b=E.filter(x=>x.at(-1)===K.r).length,d=E.length===1&&K.l===K.r?0:E.filter(x=>x[0]===K.l&&x.at(-1)===K.r&&K.l!==K.r).length;return [E.length,a,b,d]});
  let f=[1,0];for(const [e,a,b,d] of Z)f=[f[0]*e+f[1]*a,f[0]*b+f[1]*d];assert(f[0]===actual.length);
  fixtures++;extensions+=actual.length;
 }
 return {fixtures,queries,extensions};
}

const rows=census(), literal=validate();
assert(rows.map(x=>x.total).join(",")==="1,2,7,40,357,4824,96428");
assert(rows.map(x=>x.ports).join(",")==="1,3,13,86,860,12775,277251");
assert(rows.every(x=>x.ports===x.uniform&&x.fail===0&&x.misses.length===0));
assert(literal.fixtures===125&&literal.queries===20750&&literal.extensions===978538);
console.log(JSON.stringify({rows,literal},null,2));
