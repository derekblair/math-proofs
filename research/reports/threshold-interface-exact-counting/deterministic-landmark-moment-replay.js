'use strict';
console.log(JSON.stringify((() => {
 let seed=0xf081614;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 const a=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 const cmp=(x,y)=>x[0]-y[0]||x[1]-y[1];
 let tests=0,sites=0,selectCalls=0,momentQueries=0,greedySteps=0,chunkScans=0,neg=0,pos=0;
 for(let tr=0;tr<85;tr++){
  const N=2+tr%5,r=1+(tr>>2)%3,d=2+(tr>>3)%11, bits=Math.ceil(Math.log2(d)), L=1+(tr>>4)%Math.max(1,d-1),q0=1+(tr>>5)%4;
  const w=()=>rnd(11)-5,A=a(r,()=>a(N,()=>a(d,w))),B=a(r,()=>a(d,()=>a(N,w))),C=a(r,()=>a(N,()=>a(N,w))),F=a(1<<r,()=>rnd(2));
  const score=(l,i,j,k)=>[A[l][i][k]+B[l][k][j],k];
  const label=a(d,k=>k), all=[];
  function selector(key,target,ordinal){
    let lo=null,hi=null;
    for(;;){
      const E=label.filter(k=>(lo===null||cmp(key(lo),key(k))<0)&&(hi===null||cmp(key(k),key(hi))<0));
      if(!E.length){selectCalls++;return lo;}
      const mu2=E.length-1;
      const moment=sub=>{
        let m0=0,m1=0,m2=0;
        for(let c of sub){let nr=0,nr2=0;for(let t of E)if(cmp(key(t),key(c))<0){nr++;for(let u of E)if(cmp(key(u),key(c))<0)nr2++;}
          m0++;m1+=nr;m2+=nr2;}
        momentQueries++;return [m0,4*m2-4*mu2*m1+mu2*mu2*m0];
      };
      let S=E.slice();
      for(let b=bits-1;b>=0;b--){
        const I=S.filter(k=>(k>>b&1)===0),J=S.filter(k=>(k>>b&1)===1),[ni,vi]=moment(I),[nj,vj]=moment(J);
        S=ni>0&&(nj===0||vi*nj<=vj*ni)?I:J;
      }
      if(S.length!==1)throw Error("one label");
      const k=S[0],rank=label.filter(t=>cmp(key(t),key(k))<=0).length;
      if(ordinal?rank<=target:cmp(key(k),target)<0)lo=k;else hi=k;
    }
  }
  for(let i=0;i<N;i++)for(let j=0;j<N;j++){
   let row=[];
   for(let l=0;l<r;l++){
     const key=k=>score(l,i,j,k), bound=[C[l][i][j],tr&1?Infinity:-Infinity];
     const q=label.filter(k=>cmp(key(k),bound)<0).length, z=selector(key,bound,false);
     if(q!==(z===null?0:label.filter(k=>cmp(key(k),key(z))<=0).length))throw Error("boundary rank mismatch");
     const W=[];
     for(let [a,b] of [[q-L,q],[q,q+L]])if(a>=0&&b<=d){let p=selector(key,b,true),before=selector(key,a,true);
       let S=label.filter(k=>cmp(key(k),key(p))<=0&&(before===null||cmp(key(before),key(k))<0));
       if(S.length!==L)throw Error("window width");W.push(S);}
     row.push({key,bound,W});
   }
   all.push(row);sites++;
  }
  const active=all.flatMap(row=>row.flatMap(x=>x.W)), set=[];
  for(let live=active;live.length;){
    let a0=0,a1=d;
    while(a1-a0>1){
      const mid=(a0+a1)>>1;
      const M=live.reduce((s,J)=>s+J.filter(z=>a0<=z&&z<mid).length,0),P=live.reduce((s,J)=>s+J.filter(z=>mid<=z&&z<a1).length,0);
      if(M*(a1-mid)>=P*(mid-a0))a1=mid;else a0=mid;
    }
    const old=live.length;live=live.filter(J=>!J.includes(a0));if((old-live.length)*d<old*L)throw Error("greedy coverage");
    set.push(a0);greedySteps++;
  }
  for(let row of all){
    const lo=row.map(({key,bound})=>{const z=set.filter(k=>cmp(key(k),bound)<0).sort((a,b)=>cmp(key(b),key(a)));return z.length?key(z[0]):[-Infinity,-Infinity];});
    const hi=row.map(({key,bound})=>{const z=set.filter(k=>cmp(key(k),bound)>0).sort((a,b)=>cmp(key(a),key(b)));return z.length?key(z[0]):[Infinity,Infinity];});
    const bits=(k,act)=>row.reduce((s,x,l)=>s|((act?cmp(x.key(k),x.bound)<0:cmp(x.key(k),lo[l])<=0)<<l),0);
    let got=label.reduce((s,k)=>s+F[bits(k,false)],0),want=label.reduce((s,k)=>s+F[bits(k,true)],0);
    for(let l=0;l<r;l++){
      let size=0,scanned=0;const inside=k=>cmp(lo[l],row[l].key(k))<0&&cmp(row[l].key(k),hi[l])<0;
      for(let b=0;b<d;b+=q0){let c=label.slice(b,b+q0),n=c.filter(inside).length;size+=n;if(!n)continue;
       scanned+=c.length;chunkScans+=c.length;
       for(let k of c)if(inside(k)){let aa=bits(k,true),bb=bits(k,false),diff=aa^bb;if(!(diff>>l&1)||(diff&((1<<l)-1)))continue;
          let delta=F[aa]-F[bb];got+=delta;neg+=+(delta<0);pos+=+(delta>0);}
      }
      if(size>2*L||scanned>size*q0)throw Error("scan bound");
    }
    if(got!==want)throw Error("count error");
  }
  tests++;
 }
 return {tests,sites,selectCalls,momentQueries,greedySteps,chunkScans,neg,pos};
})()));
