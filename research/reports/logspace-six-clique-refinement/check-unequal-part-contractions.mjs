// Deterministic exact finite replay of both six-partite contractions and cut encoding.
// Numbers are exact integers here: all tested intermediate values are below 2^53.
let seed=13063, termChecks=0, wholeChecks=0, cutAssignments=0, cutChecks=0;
function rand(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n;}
const seq=n=>Array.from({length:n},(_,i)=>i);
function visit(sizes,fn,prefix=[]){
  if(prefix.length===sizes.length){fn(prefix);return;}
  for(let i=0;i<sizes[prefix.length];i++){prefix.push(i);visit(sizes,fn,prefix);prefix.pop();}
}
const edges=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)edges.push([i,j]);
const idx=(i,j)=>edges.findIndex(x=>x[0]===i&&x[1]===j);
function clique(tuple,W){
  return edges.reduce((p,[i,j])=>p*W(i,tuple[i],j,tuple[j]),1);
}
function digits(x,q,t){
  const a=[];for(let i=0;i<t;i++){a.push(x%q);x=Math.floor(x/q);}return a;
}
function evalBoth(W,q,t,E,F){
  const M=q**t,d=seq(M).map(x=>digits(x,q,t));let total=0;
  const J=(i,x,j,y)=>W(i,x,j,y);
  const U=(a,b,c,d)=>clique4(a,b,c,d);
  function clique4(a,b,c,d){return J(0,a,1,b)*J(0,a,2,c)*J(0,a,3,d)*J(1,b,2,c)*J(1,b,3,d)*J(2,c,3,d);}
  function kernel(a,b,c,e,ap,bp,cp,ep,S){
    const x=[...d[a],...d[b]],y=[...d[c],...d[e]], xp=[...d[ap],...d[bp]],yp=[...d[cp],...d[ep]];
    let out=1;
    for(let u=0;u<2*t;u++){
      const crossed=Number(x[u]===yp[u]&&y[u]===xp[u]);
      const aligned=Number(x[u]===xp[u]&&y[u]===yp[u]);
      out*=((S>>>u)&1)?crossed:aligned-crossed;
    }
    return out;
  }
  function variants(g,h,S,start,right){
    const out=[];
    (function walk(i,a,c,s){
      if(i===t){out.push([a,c,s]);return;}
      const u=start+i, w=q**i;
      if((S>>>u)&1){walk(i+1,a+w*(right?h[u]:g[u]),c+w*(right?g[u]:h[u]),s);return;}
      walk(i+1,a+w*g[u],c+w*h[u],s);
      walk(i+1,a+w*h[u],c+w*g[u],-s);
    })(0,0,0,1);
    return out;
  }
  for(let S=0;S<(1<<(2*t));S++){
    let factored=0,direct=0;
    visit(Array(4*t).fill(q),v=>{
      const g=v.slice(0,2*t),h=v.slice(2*t);
      for(let u=0;u<2*t;u++)if(!((S>>>u)&1)&&g[u]>=h[u])return;
      const P=variants(g,h,S,0,false),Q=variants(g,h,S,t,false),R=variants(g,h,S,0,true),A=variants(g,h,S,t,true);
      for(let e=0;e<E;e++){
        let L=0,B=0;
        for(const [a,c,s] of P)for(const [b,d,w] of Q)L+=s*w*U(a,b,c,d)*J(0,a,4,e)*J(1,b,4,e);
        for(let f=0;f<F;f++){
          let r=0,z=0;
          for(const [a,c,s] of R)r+=s*J(0,a,5,f)*J(2,c,4,e)*J(2,c,5,f);
          for(const [b,d,w] of A)z+=w*J(1,b,5,f)*J(3,d,4,e)*J(3,d,5,f);
          B+=J(4,e,5,f)*r*z;
        }
        factored+=L*B;
      }
    });
    visit([M,M,M,M,F],([a,b,cp,dp,f])=>{
      let L=0,R=0;
      visit([M,M,M,M],([c,d,ap,bp])=>{
        L+=kernel(a,b,c,d,ap,bp,cp,dp,S)*U(a,b,c,d)*J(0,ap,5,f)*J(1,bp,5,f);
      });
      for(let e=0;e<E;e++)R+=J(0,a,4,e)*J(1,b,4,e)*J(2,cp,4,e)*J(3,dp,4,e)*J(2,cp,5,f)*J(3,dp,5,f)*J(4,e,5,f);
      direct+=L*R;
    });
    if(factored!==direct)throw Error("per-subset contraction mismatch");
    total+=direct;termChecks++;
  }
  let literal=0;visit([M,M,M,M,E,F],t=>{literal+=clique(t,W);});
  if(literal!==total)throw Error("literal clique mismatch");
  wholeChecks++;
}
for(let sample=0;sample<100;sample++){
  const [q,t]=sample<68?[2,1]:sample<91?[3,1]:[2,2],M=q**t,E=1+rand(5),F=1+rand(7);
  const size=[M,M,M,M,E,F], W=edges.map(([i,j])=>seq(size[i]).map(()=>seq(size[j]).map(()=>sample%2?rand(2):rand(5)-2)));
  evalBoth((i,x,j,y)=>W[idx(i,j)][x][y],q,t,E,F);
}
for(let sample=0;sample<244;sample++){
  const widths=seq(6).map(()=>1+rand(2));
  const owner=widths.flatMap((w,i)=>Array(w).fill(i)), starts=widths.map((_,i)=>widths.slice(0,i).reduce((a,b)=>a+b,0));
  const graph=[];
  for(let i=0;i<owner.length;i++)for(let j=i+1;j<owner.length;j++)if(rand(2))graph.push([i,j]);
  const home=seq(6).map(i=>i===5?0:i+1), count=2**owner.length;let brute=0, decoded=0;
  for(let mask=0;mask<count;mask++)brute=Math.max(brute,graph.reduce((a,[i,j])=>a+((mask>>>i^mask>>>j)&1),0));
  const terms=edges.map(()=>[]);
  for(const [i,j] of graph){
    const u=owner[i],v=owner[j],w=u===v?home[u]:v;
    terms[idx(Math.min(u,w),Math.max(u,w))].push([i,j]);
  }
  const size=widths.map(x=>2**x);
  let sampleTuple, expected=0, weightTarget;
  visit(size,t=>{
    let actual=0,word=0;
    for(let i=0;i<6;i++)word|=t[i]<<starts[i];
    for(const [i,j] of graph)actual+=(word>>>i^word>>>j)&1;
    const vector=edges.map(([u,v],j)=>terms[j].reduce((s,[x,y])=>{
      const a=owner[x],b=owner[y];if((a!==u&&a!==v)||(b!==u&&b!==v))throw Error("nonlocal term");
      return s+((t[a]>>>(x-starts[a])^t[b]>>>(y-starts[b]))&1);
    },0));
    const value=vector.reduce((a,b)=>a+b,0);
    if(value!==actual)throw Error("cut decomposition mismatch");
    decoded=Math.max(decoded,value);cutAssignments++;
    if(!sampleTuple||value>expected){sampleTuple=[...t];expected=value;weightTarget=vector;}
  });
  if(brute!==decoded||expected!==brute)throw Error("max cut mismatch");
  if(weightTarget.reduce((a,b)=>a+b,0)!==brute)throw Error("target sum");
  cutChecks++;
}
if (termChecks!==508 || wholeChecks!==100 || cutAssignments!==203584 || cutChecks!==244) throw Error('fixture coverage changed');
console.log({termChecks,wholeChecks,cutAssignments,cutChecks});
