// Deterministic exact finite replay of both six-partite contractions and cut encoding.
// Numbers are exact integers here: all tested intermediate values are below 2^53.
let seed=13063, termChecks=0, wholeChecks=0, products=0;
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
function evalBoth(W,digit,q,t,E,F){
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
  function collapsed(g,h,S,start,i,j,e,f){
    let p=1;
    const weight=(u,x,y)=>digit(i,u,x,5,f)*digit(j,u,y,4,e)*digit(j,u,y,5,f);
    for(let u=0;u<t;u++){
      const k=start+u;
      p*=((S>>>k)&1)?weight(u,h[k],g[k]):weight(u,g[k],h[k])-weight(u,h[k],g[k]);
    }
    return p;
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
          const nr=collapsed(g,h,S,0,0,2,e,f),nz=collapsed(g,h,S,t,1,3,e,f);
          if(nr!==r||nz!==z)throw Error("digit product mismatch");
          products+=2;
          B+=J(4,e,5,f)*nr*nz;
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

for(let sample=0;sample<25;sample++){
 const [q,t]=sample<18?[2,1]:sample<23?[3,1]:[2,2], M=q**t,E=1+rand(3),F=1+rand(3);
 const size=[M,M,M,M,E,F];
 const W=edges.map(([i,j])=>seq(size[i]).map(()=>seq(size[j]).map(()=>rand(4)-1)));
 const isDig=(i,j)=>(j===5 && i<4)||(j===4 && [2,3].includes(i));
 const scores=edges.map(([i,j])=>isDig(i,j)?seq(t).map(u=>seq(q).map(()=>seq(size[j]).map(()=>rand(4)-1))):null);
 const digit=(i,u,x,j,y)=>scores[idx(i,j)][u][x][y];
 const factor=(i,x,j,y)=>isDig(i,j)?digits(x,q,t).reduce((s,z,u)=>s*digit(i,u,z,j,y),1):W[idx(i,j)][x][y];
 evalBoth(factor,digit,q,t,E,F);
}
if(!(9n**100n<2n**317n))throw Error("entropy certificate");
if(!(19718n**4183n>10000n**4183n*2n**4097n))throw Error("exponential base");
console.log(JSON.stringify({termChecks,wholeChecks,products}));
