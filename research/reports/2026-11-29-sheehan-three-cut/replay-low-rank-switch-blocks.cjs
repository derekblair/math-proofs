"use strict";

function verifyLowRankBlockCompression(){
  const seq=n=>Array.from({length:n},(_,i)=>i);
  const zeros=(n,m=n)=>seq(n).map(()=>seq(m).map(()=>0));
  const identity=n=>seq(n).map(i=>seq(n).map(j=>+(i===j)));
  const assert=(p,d)=>{if(!p)throw Error(JSON.stringify(d));};
  let seed=14162026;
  const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
  function reduce(a,m=a[0]?.length??0){
    const b=a.map(x=>x.slice()),piv=[];let k=0;
    for(let j=0;j<m;j++){
      let i=k;while(i<b.length&&!b[i][j])i++;
      if(i===b.length)continue;
      [b[k],b[i]]=[b[i],b[k]];
      for(let u=0;u<b.length;u++)if(u!==k&&b[u][j])for(let v=j;v<b[u].length;v++)b[u][v]^=b[k][v];
      piv.push(j);k++;
    }
    return {rows:b.slice(0,k),piv};
  }
  const inverse=a=>{
    const n=a.length;
    const rr=reduce(a.map((r,i)=>r.concat(identity(n)[i])),n);
    assert(rr.rows.length===n,a);
    return rr.rows.map(r=>r.slice(n));
  };
  const sub=(a,rows,cols=rows)=>rows.map(i=>cols.map(j=>a[i][j]));
  const sum=(a,b)=>a.map((x,i)=>x.map((v,j)=>v^b[i][j]));
  const transpose=(a,n=a[0]?.length??0)=>seq(n).map(i=>a.map(r=>r[i]));
  const prod=(a,b,n=b[0]?.length??0)=>a.map(x=>seq(n).map(k=>x.reduce((s,v,j)=>s^(v&b[j][k]),0)));
  function summary(d,u,r){
    const piv=reduce(d).piv, rest=seq(d.length).filter(i=>!piv.includes(i));
    const d00=sub(d,piv),X=sub(d,rest,piv),ui=sub(u,piv,seq(r));
    const K=prod(X,inverse(d00),piv.length);
    const un=sum(sub(u,rest,seq(r)),prod(K,ui,r));
    const Q=prod(transpose(ui,r),prod(inverse(d00),ui,r),r);
    return {Q,un};
  }
  function feasible(K,Q,N){
    const u=K.length;
    const KQ=sum(K,Q), final=KQ.map((row,i)=>row.concat(N.map(v=>v[i])));
    for(const row of N)final.push(row.concat(N.map(()=>0)));
    return reduce(final).piv.length===u+N.length;
  }
  function kernel(N,r){
    const {rows,piv}=reduce(N,r),free=seq(r).filter(i=>!piv.includes(i));
    const z=seq(r).map(i=>free.map(j=>i===j?1:piv.includes(i)?rows[piv.indexOf(i)][j]:0));
    return {rows,free,z};
  }
  const restrict=(A,z,k)=>prod(transpose(z,k),prod(A,z,k),k);
  let families=0,checks=0,mixedChecks=0,merged=0,zeroRank=0,restrictedChecks=0,hybridRestrictedChecks=0,compressedMerges=0,weightedChecks=0,exteriorChecks=0,hybridExteriorChecks=0,representativePrunes=0;
  for(let trial=0;trial<500;trial++){
    const sizes=seq(2+rand(7)).map((_,i)=>1+rand(i%2?7:5));
    const offset=[0];sizes.forEach(s=>offset.push(offset.at(-1)+s));
    const n=offset.at(-1), blocks=sizes.map((s,i)=>seq(s).map(j=>offset[i]+j));
    const side=sizes.map(()=>rand(2));
    const r0=rand(4),f=seq(n).map(()=>seq(r0).map(()=>rand(2)));
    const D=zeros(n),B=zeros(n);
    for(const b of blocks)for(const i of b)for(const j of b)if(i<=j)D[i][j]=D[j][i]=rand(2);
    for(const [i,block] of blocks.entries())for(const [j,other] of blocks.entries())if(i<j&&side[i]!==side[j]){
      for(const u of block)for(const v of other)B[u][v]=B[v][u]=f[u].reduce((s,a,k)=>s^(a&f[v][k]),0);
    }
    const T=reduce(B).piv,r=T.length,C=sub(B,T),U=sub(B,seq(n),T);
    assert(JSON.stringify(B)===JSON.stringify(prod(prod(U,inverse(C),r),transpose(U,r),n)),{trial,B});
    if(!r)zeroRank++;
    const S=blocks.map(b=>summary(sub(D,b),sub(U,b,seq(r)),r));
    const A=sum(D,B);
    const Dmix=D.map(row=>row.slice());
    const firstHalf=blocks.length>>1;
    for(let i=firstHalf;i<blocks.length;i++)for(let j=i+1;j<blocks.length;j++)
      for(const u of blocks[i])for(const v of blocks[j])Dmix[u][v]=Dmix[v][u]=rand(2);
    const Amix=sum(Dmix,B);
    let expected=0,best=null,validCount=0;
    const cost=blocks.map((_,i)=>(i&1?-1n:1n)*((1n<<BigInt(52+(trial+i)%15))+BigInt(i)));
    const req=trial%5===0?1:0, ban=trial%7===0?1<<(blocks.length-1):0;
    function allowed(m){return m&&(m&req)===req&&!(m&ban);}
    function weight(m){return cost.reduce((w,c,i)=>w+((m&(1<<i))?c:0n),0n);}
    for(let m=0;m<(1<<blocks.length);m++){
      const b=blocks.flatMap((p,i)=>(m&(1<<i))?p:[]);
      let q=zeros(r),nu=[];
      S.forEach(({Q,un},i)=>{if(m&(1<<i)){q=sum(q,Q);nu.push(...un);}});
      const literal=reduce(sub(A,b)).piv.length===b.length;
      const after=feasible(C,q,nu);
      assert(literal===after,{trial,m,literal,after});
      const K=kernel(nu,r), qK=restrict(sum(C,q),K.z,K.free.length);
      assert(literal===(K.rows.length===nu.length&&reduce(qK).piv.length===K.free.length),{trial,m});
      restrictedChecks++;
      if(literal){expected++;if(allowed(m)){validCount++;const x=weight(m);if(best===null||x<best)best=x;}}
      checks++;
      let q2=zeros(r),nu2=[];
      const right=blocks.flatMap((p,i)=>i>=firstHalf&&(m&(1<<i))?p:[]);
      S.forEach(({Q,un},i)=>{if(i<firstHalf&&(m&(1<<i))){q2=sum(q2,Q);nu2.push(...un);}});
      const u2=sub(U,right,seq(r)), k2=sum(C,q2);
      const M=sub(Dmix,right).map((row,i)=>row.concat(u2[i],nu2.map(()=>0)));
      for(let i=0;i<r;i++)M.push(u2.map(v=>v[i]).concat(k2[i],nu2.map(v=>v[i])));
      for(const v of nu2)M.push(right.map(()=>0).concat(v,nu2.map(()=>0)));
      assert((reduce(M).piv.length===M.length)===(reduce(sub(Amix,b)).piv.length===b.length),{trial,m,M});
      const K2=kernel(nu2,r),kk=K2.free.length,p=prod(u2,K2.z,kk), qr=restrict(k2,K2.z,kk);
      const W=sub(Dmix,right).map((row,i)=>row.concat(p[i]));
      for(let j=0;j<kk;j++)W.push(p.map(x=>x[j]).concat(qr[j]));
      assert((K2.rows.length===nu2.length&&reduce(W).piv.length===W.length)===(reduce(M).piv.length===M.length),{m,trial});
      hybridRestrictedChecks++;
      mixedChecks++;
    }
    function update(map,Q,N,count){
      const {rows}=reduce(N,r);
      if(rows.length!==N.length)return;
      const k=JSON.stringify([Q,rows]), prior=map.get(k);
      if(prior){prior.count+=count;merged++;}
      else map.set(k,{Q,N:rows,count});
    }
    let dp=new Map;update(dp,zeros(r),[],1);
    for(const s of S){
      const next=new Map;
      for(const {Q,N,count} of dp.values()){
        update(next,Q,N,count);
        update(next,sum(Q,s.Q),N.concat(s.un),count);
      }
      dp=next;
    }
    const actual=[...dp.values()].reduce((a,s)=>a+(feasible(C,s.Q,s.N)?s.count:0),0);
    assert(actual===expected,{trial,actual,expected});
    function compactInsert(map,K,H,has,count,best,mask){
      const key=JSON.stringify([K.rows,H,has]);const prev=map.get(key);
      if(prev){prev.count+=count;if(best<prev.best){prev.best=best;prev.mask=mask}compressedMerges++}
      else map.set(key,{K,H,has,count,best,mask});
    }
    let dp2=new Map;compactInsert(dp2,kernel([],r),C,false,1,0n,0);
    for(const [i,t] of S.entries()){
      const next=new Map;
      for(const {K,H,has,count,best,mask} of dp2.values()){
        if(!(req&(1<<i)))compactInsert(next,K,H,has,count,best,mask);
        if(ban&(1<<i))continue;
        const L=kernel(K.rows.concat(t.un),r);
        if(L.rows.length!==K.rows.length+t.un.length)continue;
        const k=L.free.length, z=sub(L.z,K.free,seq(k));
        const q=sum(restrict(H,z,k),restrict(t.Q,L.z,k));
        compactInsert(next,L,q,true,count,best+cost[i],mask|(1<<i));
      }
      dp2=next;
    }
    let c2=0,b2=null,witness=0;
    for(const {K,H,has,count,best,mask} of dp2.values()){
      if(!has||reduce(H).piv.length!==K.free.length)continue;
      c2+=count;if(b2===null||best<b2){b2=best;witness=mask;}
    }
    assert(c2===validCount&&b2===best,{trial,c2,validCount});
    if(b2!==null){
      const b=blocks.flatMap((p,i)=>(witness&(1<<i))?p:[]);
      assert(allowed(witness)&&reduce(sub(A,b)).piv.length===b.length&&weight(witness)===b2,{trial,witness});
    }
    weightedChecks++;
    function blade(K,H){
      const f=K.free.length, vectors=[];
      for(let j=0;j<f;j++){
        let x=0;for(let i=0;i<r;i++)if(K.z[i][j])x|=1<<i;
        for(let i=0;i<f;i++)if(H[i][j])x|=1<<(r+K.free[i]);
        vectors.push(x);
      }
      for(const w of K.rows){let x=0;for(let i=0;i<r;i++)if(w[i])x|=1<<(r+i);vectors.push(x);}
      let wedge=new Set([0]);
      for(const v of vectors){
        const next=new Set;
        for(const mask of wedge)for(let a=v;a;a&=a-1){const b=a&-a;if(!(mask&b)){const y=mask|b;if(next.has(y))next.delete(y);else next.add(y)}}
        wedge=next;
      }
      let x=0n;for(const m of wedge)x|=1n<<BigInt(m);return x;
    }
    function representatives(limit){
      let dp=[{K:kernel([],r),H:C,has:false,best:0n,mask:0}];
      for(let i=0;i<limit;i++){
        const t=S[i],next=[];
        for(const st of dp){
          if(!(req&(1<<i)))next.push(st);
          if(ban&(1<<i))continue;
          const L=kernel(st.K.rows.concat(t.un),r);
          if(L.rows.length!==st.K.rows.length+t.un.length)continue;
          const k=L.free.length,z=sub(L.z,st.K.free,seq(k));
          const h=sum(restrict(st.H,z,k),restrict(t.Q,L.z,k));
          next.push({K:L,H:h,has:true,best:st.best+cost[i],mask:st.mask|(1<<i)});
        }
        next.sort((a,b)=>a.best<b.best?-1:a.best>b.best?1:0);
        const bases=[new Map,new Map];dp=[];
        for(const st of next){
          const map=bases[+st.has];let x=blade(st.K,st.H);
          while(x){const p=x.toString(2).length-1;if(!map.has(p)){map.set(p,x);dp.push(st);break}x^=map.get(p);}
          if(!x)representativePrunes++;
        }
      }
      return dp;
    }
    const rep=representatives(blocks.length);
    const repBest=rep.filter(({has,K,H})=>has&&reduce(H).piv.length===K.free.length).map(x=>x.best).sort((a,b)=>a<b?-1:a>b?1:0)[0]??null;
    assert(repBest===best,{trial});exteriorChecks++;
    const shortRep=representatives(firstHalf);
    for(let m=0;m<(1<<(blocks.length-firstHalf));m++){
      const ss=m<<firstHalf,b=blocks.flatMap((p,i)=>(ss&(1<<i))?p:[]);
      const u2=sub(U,b,seq(r));let literal=null,compressed=null;
      for(let l=0;l<(1<<firstHalf);l++)if(allowed(l|ss)){
        const v=blocks.flatMap((p,i)=>((l|ss)&(1<<i))?p:[]);
        if(reduce(sub(Amix,v)).piv.length!==v.length)continue;
        const w=weight(l);if(literal===null||w<literal)literal=w;
      }
      for(const {K,H,mask,best} of shortRep)if(allowed(mask|ss)){
        const k=K.free.length,p=prod(u2,K.z,k);
        const W=sub(Dmix,b).map((row,i)=>row.concat(p[i]));
        for(let i=0;i<k;i++)W.push(p.map(row=>row[i]).concat(H[i]));
        if(reduce(W).piv.length!==W.length)continue;
        if(compressed===null||best<compressed)compressed=best;
      }
      assert(literal===compressed,{trial,m});
      hybridExteriorChecks++;
    }
    families++;
  }
  return {families,checks,mixedChecks,merged,zeroRank,restrictedChecks,hybridRestrictedChecks,compressedMerges,weightedChecks,exteriorChecks,hybridExteriorChecks,representativePrunes};
}
console.log(JSON.stringify(verifyLowRankBlockCompression(),null,2));
