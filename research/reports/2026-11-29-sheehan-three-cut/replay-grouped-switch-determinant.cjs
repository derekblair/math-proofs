"use strict";

function verifyGroupedSwitchDeterminant() {
  const seq=n=>Array.from({length:n},(_,i)=>i);
  const assert=(p,d)=>{if(!p)throw Error(JSON.stringify(d));};
  let state=978173;
  const random=n=>((state=(Math.imul(state,1664525)+1013904223)>>>0)>>>8)%n;
  function shuffle(a){for(let i=a.length-1;i>0;i--){const j=random(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
  function rank(a) {
    const b=a.map(r=>r.slice());let k=0;
    for(let i=0;i<b.length;i++){
      const j=b.findIndex((row,h)=>h>=k&&row[i]);
      if(j<0)continue;
      [b[k],b[j]]=[b[j],b[k]];
      for(let h=k+1;h<b.length;h++)if(b[h][i])for(let t=i;t<b.length;t++)b[h][t]^=b[k][t];
      k++;
    }
    return k;
  }
  function count(n,es){
    const p=seq(n);
    const find=a=>p[a]===a?a:p[a]=find(p[a]);
    for(const [a,b] of es)p[find(a)]=find(b);
    return new Set(p.map((_,v)=>find(v))).size;
  }
  function mul(a,b){let c=0;while(b){if(b&1)c^=a;b>>>=1;a=(a<<1)^((a&128)?0x11b:0);}return c;}
  const inv=seq(256).map(a=>a?seq(256).find(b=>mul(a,b)===1):0);
  function det(a){
    const b=a.map(r=>r.slice());let v=1;
    for(let i=0;i<b.length;i++){
      const j=b.findIndex((r,h)=>h>=i&&r[i]);
      if(j<0)return 0;
      [b[i],b[j]]=[b[j],b[i]];
      const p=b[i][i];v=mul(v,p);
      for(let h=i+1;h<b.length;h++){
        const c=mul(b[h][i],inv[p]);
        for(let t=i;t<b.length;t++)b[h][t]^=mul(c,b[i][t]);
      }
    }
    return v;
  }
  let graphs=0,subsets=0,twisted=0,evals=0,constraints=0,nontrivial=0,weighted=0,recoveries=0,zeros=0,branchIdentities=0;
  for(let trial=0;trial<600;trial++){
    const groupSizes=seq(1+random(7)).map(()=>2+random(trial%3===0?4:2));
    const n=groupSizes.reduce((s,k)=>s+k,0), ls=shuffle(seq(n));
    let off=0;
    const groups=groupSizes.map(k=>{
      const g=ls.slice(off,off+k).map(j=>({j,forward:Boolean(random(2))}));off+=k;return g;
    });
    const ref=new Map(groups.map(g=>[g[0].j,g]));
    const word=seq(n).flatMap(j=>{
      const g=ref.get(j);
      if(!g)return [{j,forward:true}];
      const tail=g.slice(1);
      return g[0].forward?tail.reverse().map(x=>({j:x.j,forward:!x.forward})):tail;
    });
    const variables=groups.flatMap(g=>g.slice(1).map(x=>x.j));
    const loc=variables.map(j=>word.flatMap((x,i)=>x.j===j?[i]:[]));
    const a=loc.map(([l,r],i)=>loc.map(([c,d],j)=>i===j?
      Number(word[l].forward===word[r].forward):Number((l<c&&c<r)!==(l<d&&d<r))));
    if(a.some((row,i)=>row[i]))twisted++;
    off=0;
    const inds=groups.map(g=>{const ix=seq(g.length-1).map((_,i)=>off+i);off+=ix.length;return ix;});
    const rim=seq(3*n).map(v=>[v,(v+1)%(3*n)]);
    const a0=x=>3*x.j+(x.forward?0:1);
    const a1=x=>3*x.j+(x.forward?1:0);
    const blue=groups.map(g=>g.map((x,i)=>[a1(x),a0(g[(i+1)%g.length])]));
    const owner=new Map(groups.flatMap((g,i)=>g.map(x=>[x.j,i])));
    const feasible=[];
    for(let mask=0;mask<(1<<groups.length);mask++){
      const selected=i=>Boolean(mask&(1<<i));
      const es=rim.filter(([v])=>v%3!==0||!selected(owner.get(v/3)));
      blue.forEach((x,i)=>{if(selected(i))es.push(...x);});
      const c=count(3*n,es);
      const ix=inds.flatMap((x,i)=>selected(i)?x:[]);
      const sub=ix.map(i=>ix.map(j=>a[i][j]));
      assert(c===1+ix.length-rank(sub),{trial,mask,c,sub});
      if(c===1)feasible.push(mask);
      subsets++;
    }
    if(feasible.length>1)nontrivial++;
    if(groupSizes.every(x=>x<=3)){
      const all=(1<<groups.length)-1;
      const evaluate=(req,ban,x)=>{
        const allowed=inds.flatMap((I,i)=>(ban&(1<<i))?[]:I);
        const originalToNew=new Map(allowed.map((u,i)=>[u,i]));
        const b=allowed.map(i=>allowed.map(j=>a[i][j]));
        let empty=1;
        for(let i=0;i<inds.length;i++)if(!((req|ban)&(1<<i))){
          const [v,w=v]=inds[i],j=originalToNew.get(v),k=originalToNew.get(w);
          b[j][k]^=x[i];if(j!==k)b[k][j]^=x[i];
          empty=mul(empty,j===k?x[i]:mul(x[i],x[i]));
        }
        return det(b)^(req?0:empty);
      };
      for(let test=0;test<3;test++){
        let req=test?random(all+1):0,ban=test?random(all+1)&~req:0;
        const possible=feasible.some(v=>v&&(v&req)===req&&!(v&ban));
        let x,value;
        for(let attempt=0;attempt<8;attempt++){
          x=inds.map(()=>random(256)); value=evaluate(req,ban,x);if(value)break;
        }
        assert(Boolean(value)===possible,{trial,test,req,ban,value});
        if(!value){zeros++;continue}
        for(let j=0;j<inds.length;j++)if(!((req|ban)&(1<<j))){
          const b=1<<j, choose=evaluate(req|b,ban,x), omit=evaluate(req,ban|b,x);
          const multiplier=inds[j].length===1?x[j]:mul(x[j],x[j]);
          assert(value===(choose^mul(multiplier,omit)),{test,trial,j,req,ban});branchIdentities++;
          if(choose){req|=b;value=choose;}
          else{ban|=b;assert(omit,{trial,j});value=omit;}
        }
        assert(req!==0&&feasible.includes(req),{req,trial});recoveries++;
      }
      for(let it=0;it<9;it++){
        const b=a.map(row=>row.slice()), xs=groups.map(()=>random(256));
        const required=it>=3?random(1<<groups.length):0;
        const t=random(256);
        for(let i=0;i<groups.length;i++) {
          const w=1+random(4);
          const exponent=it%2?2*w/inds[i].length:0;
          for(let e=0;e<exponent;e++)xs[i]=mul(xs[i],t);
        }
        if(it%2)weighted++;
        const excludeEmpty=it%3===1&&!required;
        for(let i=0;i<inds.length;i++){
          if(required&(1<<i))xs[i]=0;
          const [u,v=u]=inds[i];
          b[u][v]^=xs[i];
          if(u!==v)b[v][u]^=xs[i];
        }
        function omits(mask){
          let term=1;
          for(let i=0;i<inds.length;i++)if(!(mask&(1<<i))){
            const x=xs[i];term=mul(term,inds[i].length===1?x:mul(x,x));
          }
          return term;
        }
        let value=0;
        for(const mask of feasible)if(mask||!excludeEmpty)value^=omits(mask);
        assert(value===(det(b)^(excludeEmpty?omits(0):0)),{trial,it,b,value});
        evals++;
        if(required)constraints++;
      }
    }
    graphs++;
  }
  return {graphs,subsets,twisted,evals,constraints,nontrivial,weighted,recoveries,zeros,branchIdentities};
}
console.log(JSON.stringify(verifyGroupedSwitchDeterminant(), null, 2));


function checkDisconnectedInputRing() {
  const results=[];
  for(const m of [4,9,13]){
    const word=Array.from({length:m},(_,i)=>[(i+m-1)%m,i,(i+1)%m]).flat().concat(m,m,m);
    const q=word.length,n=3*q;
    const pred=word.map((g,j)=>{let p=(j+q-1)%q;while(word[p]!==g)p=(p+q-1)%q;return p;});
    const H=Array.from({length:n},(_,v)=>[v,(v+1)%n]);
    const B=pred.map((p,j)=>[3*j,3*p+1]);
    const F=B.concat(pred.map((_,j)=>[3*j,3*((j+1)%q)+1]),pred.map((_,j)=>[3*j+2,3*((j+1)%q)+2]));
    const edges=H.concat(F);
    const keys=new Set(edges.map(([u,v])=>Math.min(u,v)+","+Math.max(u,v)));
    if(keys.size!==edges.length)throw Error("non-simple");
    let fullComponents,good=[];
    for(let s=0;s<(1<<(m+1));s++){
      const E=H.filter(([u])=>u%3!==0||!(s&(1<<word[u/3]))).concat(B.filter((_,j)=>s&(1<<word[j])));
      const p=Array.from({length:n},(_,i)=>i);
      const find=i=>i===p[i]?i:p[i]=find(p[i]);
      for(const [u,v] of E)p[find(u)]=find(v);
      const c=new Set(p.map((_,i)=>find(i))).size;
      if(c===1)good.push(s);
      if(s===(1<<(m+1))-1)fullComponents=c;
    }
    if(good.length!==2||good[0]!==0||good[1]!==((1<<m)-1)||fullComponents!==3)throw Error("wrong feasible supports");
    results.push({m,n,options:1<<(m+1),fullComponents});
  }
  return results;
}
console.log(JSON.stringify(checkDisconnectedInputRing(), null, 2));
