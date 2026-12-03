// Exact signed-overlap replay for order 62, support 28, degree excess 2.
// The small correspondence search is adapted from the earlier support-29 proof.
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);
function masks(n,k){const out=[];for(let i=0;i<1<<n;i++)if(pop(i)===k)out.push(i);return out;}
const types=(file,delta)=>JSON.parse(fs.readFileSync(file,'utf8')).types
 .filter(t=>t.maxThreshold==='inf'||t.maxThreshold>delta).map(t=>t.adj);
const ordinary=types(process.argv[2],4);
const nine=types(process.argv[3],2);
const eleven=types(process.argv[4],-2);
assert.equal(ordinary.length,7);
console.log('ordinary and exceptional chart counts',ordinary.length,nine.length,eleven.length);
const near=new Map();
for(const T of ordinary){
 const d=T.map(pop),lo=pos(d.reduce((m,x,i)=>m|(x===2?1<<i:0),0)),hi=pos(d.reduce((m,x,i)=>m|(x===4?1<<i:0),0));
 assert(lo.length%2===0);
 assert(hi.length===0||hi.length===2);
 if(hi.length){
  const [x,y]=hi;assert(!(T[x]>>y&1));assert.equal(pop(T[x]|T[y]),6);
  const mid=pos(T[x]&T[y]);assert.equal(mid.length,2);assert(mid.every(i=>d[i]===2));
  const X=pos(T[x]&~T[y]),Y=pos(T[y]&~T[x]);
  assert(X.every(i=>Y.some(j=>T[i]>>j&1)));assert(Y.every(i=>X.some(j=>T[i]>>j&1)));
  if(lo.length===4)assert(lo.every(i=>lo.every(j=>!(T[i]>>j&1))));
 }else if(lo.length===2){
  assert.equal(T[lo[0]]&T[lo[1]],0);assert(!(T[lo[0]]>>lo[1]&1));
 }
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)if(T[i]===T[j]){
  if(d[i]===2)assert(pos(T[i]).every(k=>d[k]===4));
  if(d[i]===3){const v=pos(T[i]).map(k=>d[k]).sort();assert.deepEqual(v,[3,3,4]);}
 }
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(i!==j&&!(T[i]>>j&1)){
  const k=[d[i],d[j],pop(T[i]&T[j])].join(',');
  if(!near.has(k))near.set(k,[]);
  near.get(k).push([T,i,j]);
 }
}
function allowedAt(A,B,phi,u,v,P){
 const jx=A[u],jy=B[v], d1=pop(jx), d2=pop(jy);
 const inv=Array(B.length).fill(-1);
 for(let i=0;i<A.length;i++)if(phi[i]>=0)inv[phi[i]]=i;
 const X=pos(jx),Y=pos(jy).map(z=>inv[z]>=0?inv[z]:12+z), common=X.filter(z=>Y.includes(z));
 const V=X.concat(Y.filter(z=>!X.includes(z)));
 const ex=near.get([d1,d2,common.length].join(','));if(!ex)return false;
 const at=(z,k)=>k===0?(z<12?z:-1):(z>=12?z-12:phi[z]);
 const known=(z,t)=>X.includes(z)&&X.includes(t)?A[at(z,0)]>>at(t,0)&1:
                       Y.includes(z)&&Y.includes(t)?B[at(z,1)]>>at(t,1)&1:null;
 const islow=(z)=>(z<9&&(P>>z&1))||((P>>u&1)&&common.includes(z));
 for(const [T,e,f] of ex){
  const m=Array(V.length).fill(-1),d=T.map(pop);
  const allowed=V.map(z=>pos((X.includes(z)?T[e]&~(1<<f):255^T[e])&(Y.includes(z)?T[f]&~(1<<e):255^T[f])&~((1<<e)|(1<<f))).filter(i=>!islow(z)||d[i]===2));
  const order=V.map((_,i)=>i).sort((a,b)=>allowed[a].length-allowed[b].length);
  function rec(q,used){
   if(q===V.length)return true;
   const vi=order[q];
   for(const i of allowed[vi])if(!(used>>i&1)){
    let ok=true;for(let k=0;k<q;k++){const vj=order[k], a=known(V[vi],V[vj]); if(a!==null&&(T[i]>>m[vj]&1)!==a){ok=false;break;}}
    if(ok){m[vi]=i;if(rec(q+1,used|(1<<i)))return true;}
   }
   return false;
  }
  if(rec(0,0))return true;
 }
 return false;
}

function compCross(A,B,phi,P,rmax){
 const pv=pos(P), PH=pv.reduce((m,u)=>m|(1<<phi[u]),0);
 const sd=[A,B],pd=[P,PH],sizes=[A.length,B.length];
 const left=pos(((1<<A.length)-1)^P),right=pos(((1<<B.length)-1)^PH);
 const inv=Array(B.length).fill(-1);for(const p of pv)inv[phi[p]]=p;
 // Opposite slots have disjoint names, while common slots are identified once.
 const rep=(side,z)=> !side?z:(inv[z]>=0?inv[z]:12+z);
 const raw=(side,z)=> !side?z:(z>=12?z-12:phi[z]);
 const E=new Map(); let count=0;
 const knownIdx=(u,v)=>E.get(u*16+v);
 const pieces=[];
 for(const p of pv){
  const x=pos(A[p]&~P),y=pos(B[phi[p]]&~PH), bundle=[];
  assert.equal(x.length,2);assert.equal(y.length,2);
  for(const u of x)for(const v of y){
   const k=u*16+v;
   if(!E.has(k))E.set(k,count++);
   bundle.push(1<<E.get(k));
  }
  pieces.push(bundle);
 }
 assert(count<=28);
 const complete=new Set();
 function gen(i,seen,took){
  if(i===pieces.length){complete.add(took);return;}
  const bits=pieces[i],mas=bits.reduce((a,b)=>a|b,0);
  for(const toggle of [6,7,9,11,13,14,15]){
   const pattern=bits.reduce((m,w,k)=>m|((toggle>>k&1)?w:0),0);
   if(!((pattern^took)&mas&seen))gen(i+1,seen|mas,took|pattern);
  }
 }
 gen(0,0,0);
 function ordAt(side,v,took){
  const A0=sd[side], A1=sd[1-side], V=rep(side,v);
  const nearP=pos(A0[v]&pd[side]);
  const local=pos(A0[v]).map(z=>rep(side,z));
  const outsiders=(side===0?right:left).filter(z=>{
   const k=side===0?knownIdx(v,z):knownIdx(z,v);
   return k!==undefined&&((took>>k)&1);
  }).map(z=>rep(1-side,z));
  const adj0=new Set(local), required=new Map(), all=local.concat(outsiders,[24+side]);
  const own=24+side;
  if(all.length>8)return -1;
  required.set(own,adj0);
  for(const u of nearP){
   const U=rep(side,u), u2=side===0?phi[u]:inv[u];
   const N=new Set([own]);
   for(const x of outsiders)if(A1[u2]>>raw(1-side,x)&1)N.add(x);
   required.set(U,N);
  }
  function adjacency(u,w){
   if(required.has(u))return required.get(u).has(w)?1:0;
   if(required.has(w))return required.get(w).has(u)?1:0;
   const su=u>=12?1:0,sw=w>=12?1:0;
   if((u<12&&phi[u]>=0)||(w<12&&phi[w]>=0)){
    const si=(u>=12||w>=12)?1:0;
    return (sd[si][raw(si,u)]>>raw(si,w))&1;
   }
   if(su===sw)return (sd[su][raw(su,u)]>>raw(su,w))&1;
   const k=su===0?knownIdx(u,w-12):knownIdx(w,u-12);
   return k===undefined?null:((took>>k)&1);
  }
  let best=9;
  for(const T of ordinary){
   const d=T.map(pop),choices=all.map(v=>pos(255).filter(j=>!required.has(v)||required.get(v).size===d[j]));
   const order=all.map((_,i)=>i).sort((a,b)=>choices[a].length-choices[b].length);
   const match=new Array(all.length).fill(-1);
   function sub(n,used){
    if(n===all.length)return true;
    const r=order[n];
    for(const k of choices[r])if(!(used>>k&1)){
     let ok=true;for(let i=0;i<n;i++){
      const t=order[i],a=adjacency(all[r],all[t]);
      if(a!==null&&a!==((T[k]>>match[t])&1)){ok=false;break;}
     }
     if(ok){match[r]=k;if(sub(n+1,used|(1<<k)))return true;}
    }
    return false;
   }
   if(sub(0,0)){best=Math.min(best,pop(A0[v])<4&&d.includes(4)?1:0);if(best===0)break;}
  }
  return best===9?-1:best;
 }
 let best=9;
 for(const take of complete){
  let z=0,ok=true;
  for(const [side,group] of [[0,left],[1,right]]) for(const u of group) {
   if(!(sd[side][u]&pd[side]))continue;
   const a=ordAt(side,u,take);
   if(a<0){ok=false;break;}z+=a;
   if(z>=best||z>rmax){ok=false;break;}
  }
  if(ok){best=z;if(z===0)break;}
 }
 return best;
}
function compFinalCross(A,B,phi,P,rmax){
 const pv=pos(P), PH=pv.reduce((m,u)=>m|(1<<phi[u]),0);
 const sd=[A,B],pd=[P,PH],sizes=[A.length,B.length];
 const ah=pos(((1<<A.length)-1)^P).find(i=>pop(A[i])===4);
 const left=pos(((1<<A.length)-1)^P),right=pos(((1<<B.length)-1)^PH);
 const inv=Array(B.length).fill(-1);for(const p of pv)inv[phi[p]]=p;
 // Opposite slots have disjoint names, while common slots are identified once.
 const rep=(side,z)=> !side?z:(inv[z]>=0?inv[z]:12+z);
 const raw=(side,z)=> !side?z:(z>=12?z-12:phi[z]);
 const E=new Map(); let count=0;
 const knownIdx=(u,v)=>E.get(u*16+v);
 const pieces=[];
 for(const p of pv){
  const x=pos(A[p]&~P),y=pos(B[phi[p]]&~PH), bundle=[];
  assert.equal(x.length,2);assert.equal(y.length,2);
  for(const u of x)for(const v of y){
   const k=u*16+v;
   if(!E.has(k))E.set(k,count++);
   bundle.push(1<<E.get(k));
  }
  pieces.push(bundle);
 }
 assert(count<=28);
 const complete=new Set();
 function gen(i,seen,took){
  if(i===pieces.length){complete.add(took);return;}
  const bits=pieces[i],mas=bits.reduce((a,b)=>a|b,0);
  for(const toggle of [15]){
   const pattern=bits.reduce((m,w,k)=>m|((toggle>>k&1)?w:0),0);
   if(!((pattern^took)&mas&seen))gen(i+1,seen|mas,took|pattern);
  }
 }
 gen(0,0,0);
 function ordAt(side,v,took){
  const A0=sd[side], A1=sd[1-side], V=rep(side,v);
  const nearP=pos(A0[v]&pd[side]);
  const local=pos(A0[v]).map(z=>rep(side,z));
  const outsiders=(side===0?right:left).filter(z=>{
   const k=side===0?knownIdx(v,z):knownIdx(z,v);
   return k!==undefined&&((took>>k)&1);
  }).map(z=>rep(1-side,z));
  const adj0=new Set(local), required=new Map(), all=local.concat(outsiders,[24+side]);
  const own=24+side;
  if(all.length>8)return -1;
  required.set(own,adj0);
  for(const u of nearP){
   const U=rep(side,u), u2=side===0?phi[u]:inv[u];
   const N=new Set([own]);
   for(const x of outsiders)if(A1[u2]>>raw(1-side,x)&1)N.add(x);
   required.set(U,N);
  }
  function adjacency(u,w){
   if(required.has(u))return required.get(u).has(w)?1:0;
   if(required.has(w))return required.get(w).has(u)?1:0;
   const su=u>=12?1:0,sw=w>=12?1:0;
   if((u<12&&phi[u]>=0)||(w<12&&phi[w]>=0)){
    const si=(u>=12||w>=12)?1:0;
    return (sd[si][raw(si,u)]>>raw(si,w))&1;
   }
   if(su===sw)return (sd[su][raw(su,u)]>>raw(su,w))&1;
   const k=su===0?knownIdx(u,w-12):knownIdx(w,u-12);
   return k===undefined?null:((took>>k)&1);
  }
  const options=[];
  for(const T of ordinary){
   const d=T.map(pop);
   if(side===1&&pop(A0[v])<4&&d.includes(4))continue;
   const choices=all.map(v=>pos(255).filter(j=>
        (!required.has(v)||required.get(v).size===d[j])&&
        !(outsiders.includes(v)&&d[j]===2)&&
        !(side===0&&outsiders.includes(v)&&pop(B[raw(1,v)])<4&&d[j]===4)));

   const order=all.map((_,i)=>i).sort((a,b)=>choices[a].length-choices[b].length);
   const match=new Array(all.length).fill(-1);
   let want=0; const ai=all.indexOf(ah);
   function sub(n,used){
    if(n===all.length)return side!==0||d[match[ai]]===2+want;
    const r=order[n];
    for(const k of choices[r])if(!(used>>k&1)){
     let ok=true;for(let i=0;i<n;i++){
      const t=order[i],a=adjacency(all[r],all[t]);
      if(a!==null&&a!==((T[k]>>match[t])&1)){ok=false;break;}
     }
     if(ok){match[r]=k;if(sub(n+1,used|(1<<k)))return true;}
    }
    return false;
   }
   let h=pop(A0[v])<4&&d.includes(4)?1:0;
   for(want=0;want<(side?1:2);want++)if(sub(0,0)){
    const w=side===0&&want===0?1:0;
    if(!options.some(x=>x[0]===h&&x[1]===w))options.push([h,w]);
   }
  }
  return options;
 }
 let best=9;
 for(const take of complete){
  let ks=[[0,0]];
  for(const [side,group] of [[0,left],[1,right]]) for(const u of group) {
   if(!(sd[side][u]&pd[side]))continue;
   const a=ordAt(side,u,take),tmp=[];
   for(const [h,k] of ks)for(const [x,j] of a)if(h+x<=rmax&&k+j<=2&&!tmp.some(z=>z[0]===h+x&&z[1]===k+j))tmp.push([h+x,k+j]);
   ks=tmp;
   if(!ks.length)break;
  }
  for(const [h,k] of ks)if(k===2)best=Math.min(best,h);
 }
 return best;
}
const hist=new Map(), examples={}, prior=new Set();let leaves=0,passes=0,final=0,prePass=0;
const lowEntry=(G,C)=>{const V=pos(C), ds=G.map(x=>pop(x&C));return [C,V,ds,V.map(i=>ds[i]).sort().join("")]};
for(let b=Number(process.env.BSTART||0);b<Number(process.env.BSTOP||eleven.length);b++){
 const BB=eleven[b],hhB=BB.map(pop).reduce((m,x,i)=>m|(x===4?1<<i:0),0);
 if(pop(hhB)<3)continue;
 const catalogB=Array.from({length:8},()=>new Map());
 for(let c=3;c<=7;c++)for(const M of masks(11,c)){
  const inc=pop(M&hhB);if(inc<3)continue;
  const G=lowEntry(BB,M);const key=G[3];let L=catalogB[c].get(key);
  if(!L)catalogB[c].set(key,L=[]);L.push([M,G[1],G[2],inc]);
 }
 for(let a=0;a<nine.length;a++){
 const A=nine[a],B=eleven[b],d1=A.map(pop),d2=B.map(pop);
 const high1=d1.reduce((m,x,i)=>m|(x===4?1<<i:0),0),high2=d2.reduce((m,x,i)=>m|(x===4?1<<i:0),0);
 const h1=pop(high1),h2=pop(high2);
 if(h1<3||h2<3||(h1+h2)%2)continue;
 const H1=pos(high1).reduce((s,i)=>s+pop(A[i]&high1),0)/2;
 const H2=pos(high2).reduce((s,i)=>s+pop(B[i]&high2),0)/2;
 const l1=d1.filter(x=>x===2).length,l2=d2.filter(x=>x===2).length;
 if((l1+l2)%2)continue;
 for(const p of [3,4]){
  if(p>Math.min(h1,h2))continue;
  const q=h1+h2-2*p;
  if(q/2>Math.min(p,H1,H2))continue;
  for(let c=p;c<=7;c++)for(const C1 of masks(9,c)) {
   if(pop(C1&high1)<p)continue;
   const [_,C,uD,key1]=lowEntry(A,C1);
   for(const [C2,Z,vD,highCount] of catalogB[c].get(key1)||[]){
    if(highCount<p)continue;
    const cand=C.map(i=>Z.filter(j=>uD[i]===vD[j]&&near.has([d1[i],d2[j],uD[i]].join(','))&&(!(d1[i]===4&&d2[j]===4)||uD[i]===2)));
    const ix=C.map((_,i)=>i).sort((a,b)=>cand[a].length-cand[b].length);
    const phi=Array(9).fill(-1);
    function match(s,used,P){
     if(pop(P)>p||pop(P)+C.length-s<p)return;
     if(s===C.length){
      leaves++;
      const D=pos(P).reduce((s,i)=>s+pop(A[i]&P),0)/2;
      if(D<q/2||c<3*p-2*D||D>H1||D>H2)return;
      if(C.some(x=>!(P>>x&1)&&pop(A[x]&P)>1))return;
      if(C.some(x=>!allowedAt(A,B,phi,x,phi[x],P)))return;
      let num=0;
      for(let rr=0;rr<=D-q/2;rr++){
       if(q===0&&rr>0&&rr<3)continue;
       const hh=2*p+3*q/2+rr;
       for(let ll=hh;ll>=2*(p+q+rr)-D;ll-=3)if(2*ll>=2*(p+q+rr)+l1+l2)num++;
      }
      if(num){
       prePass+=num;
       if(!(p===4&&c===4&&D===4&&h1===5&&2<=q&&q<=8))throw new Error('new geometry '+JSON.stringify({p,c,D,h1,h2,q,A,B,phi}));
      }else return;
      if(q>4)return;
      const PH=pos(P).reduce((M,u)=>M|1<<phi[u],0),ky=[a,b,P,PH].join(',');
      if(prior.has(ky))return; prior.add(ky);
      const forced=compCross(A,B,phi,P,D-q/2);
      if(forced>D-q/2)return;
      for(let r=Math.max(forced,q/2-1);r<=D-q/2;r++){
       if(q===0&&r>0&&r<3)continue;
       const H=2*p+3*q/2+r;
       for(let L=H;L>=2*(p+q+r)-D;L-=3)if(2*L>=2*(p+q+r)+l1+l2){
        passes++;
        if(q===4&&r===2&&H===16&&L===16){
         const image=pos(P).reduce((M,z)=>M|1<<phi[z],0);
         const identical=pos(P).some(u=>pos(P).some(v=>v>u&&!(A[u]>>v&1)&&pop(B[phi[u]]&B[phi[v]]&~image)===2));
         if(!identical&&compFinalCross(A,B,phi,P,2)<=2)final++;

        }
        const key=[p,q,r,D,c,H,L].join(',');hist.set(key,(hist.get(key)||0)+1);
        if(!examples[key])examples[key]=[A,B,[...phi],P];
       }
      }
      return;
     }
     const at=ix[s],u=C[at];
     for(const v of cand[at])if(!(used>>v&1)){
      let ok=true; for(let k=0;k<s;k++){const z=C[ix[k]];if(((A[u]>>z)&1)!==((B[v]>>phi[z])&1)){ok=false;break;}}
      if(ok){phi[u]=v;match(s+1,used|1<<v,P|(d1[u]===4&&d2[v]===4?1<<u:0));phi[u]=-1;}
     }
    }
    match(0,0,0);
   }
  }
 }
 }
 if(process.env.PROGRESS&&b%250===0)console.error('progress',b,leaves,prePass,passes);
}

assert(nine.every(A=>A.filter(x=>pop(x)===4).length<=5));
const ho=nine.filter(A=>A.filter(x=>pop(x)===4).length===5);
assert.deepEqual(ho,[[240,240,448,448,259,259,15,15,60]]);

assert.equal(eleven.length,3391);
assert.equal(nine.length,53);
assert.deepEqual([leaves,prePass,prior.size,passes,final],[681354,19864,577,42,0]);
assert.deepEqual([...hist],[["4,4,2,4,4,16,16",42]]);
console.log('leaves',leaves,'preliminary placements',prePass,'alignment geometries at q<=4',prior.size,'intermediate passes',passes,'final',final);
console.log('terminal (p,q,r,D,c,H,L)=4,4,2,4,4,16,16 multiplicity',hist.get('4,4,2,4,4,16,16'));
