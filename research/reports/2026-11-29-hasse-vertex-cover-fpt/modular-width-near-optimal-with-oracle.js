"use strict";

function replay() {
  const factorial = [1n];
  for(let i=1;i<=24;i++)factorial.push(factorial.at(-1)*BigInt(i));
  function choose(n,k){
    if(k<0||k>n)return 0n;
    return factorial[n]/(factorial[k]*factorial[n-k]);
  }
  function vectors(caps,visit,i=0,row=[]){
    if(i===caps.length){visit(row);return;}
    for(let x=0;x<=caps[i];x++)vectors(caps,visit,i+1,[...row,x]);
  }
  function reach(P){
    const a=P.slice();
    for(let k=0;k<a.length;k++)for(let u=0;u<a.length;u++)if(a[u]&(1<<k))a[u]|=a[k];
    return a;
  }
  const fs = require("node:fs");
  const mode = process.argv[2], file = process.argv[3];
  if (!file || !["--record", "--oracle"].includes(mode))
    throw Error("Usage: node modular-width-near-optimal-with-oracle.js --record|--oracle FILE");
  const req = new Set(), cache = mode === "--oracle" ? JSON.parse(fs.readFileSync(file, "utf8")) : null;
  process.on("exit", (status) => {
    if (status === 0 && !cache) fs.writeFileSync(file, JSON.stringify(Array.from(req)));
  });
  function words(Q,length,first){
    const key=JSON.stringify([Q,length,first??null]);
    req.add(key);
    if (cache) {
      if (!(key in cache)) throw Error("missing oracle: "+key);
      return cache[key].map(BigInt);
    }
    const a=length.slice(),n=a.reduce((x,y)=>x+y,0),out=Array(n+1).fill(0n);
    function walk(last,p,b){
      if(p===n){out[b]++;return;}
      for(let u=0;u<a.length;u++){
        if(!a[u]||(!p&&first!==undefined&&first!==u))continue;
        if(a.some((x,v)=>x&&(Q[u]&(1<<v))))continue;
        a[u]--;walk(u,p+1,b+Number(last>=0&&Boolean(Q[u]&(1<<last))));a[u]++;
      }
    }
    walk(-1,0,0);return out;
  }
  function node(kind,kids=[],Q=[]){
    const ns=kids.map(x=>x.n),n=ns.reduce((a,b)=>a+b,kind==="leaf"?1:0);
    let max=kids.reduce((a,b)=>a+b.max,0);
    if(kind==="series")max+=kids.length-1;
    if(kind==="prime"){
      const r=kids.map(x=>x.max===x.n-1?1:2);
      max+=words(Q,r).findLastIndex(x=>x>0n);
    }
    return {kind,kids,Q,ns,n,max};
  }
  function profile(T,D,first){
    const {kind,kids,Q,n,max}=T,out=Array(n).fill(0n);
    if(kind==="leaf"){out[0]=1n;return out;}
    let f, sub;
    if(first!==undefined){
      sub=first;f=0;
      while(sub>=kids[f].n)sub-=kids[f++].n;
      if(kind==="series"&&f!==0)return out;
    }
    const Child=kids.map((t,i)=>profile(t,D,i===f?sub:undefined));
    if(kind==="series"){
      let coeff=[1n,...Array(D).fill(0n)];
      kids.forEach((t,i)=>{
        const next=Array(D+1).fill(0n);
        for(let a=0;a<=D;a++)for(let b=0;a+b<=D&&b<=t.max;b++){
          next[a+b]+=coeff[a]*Child[i][t.max-b];
        }
        coeff=next;
      });
      for(let d=0;d<=D;d++)if(max>=d)out[max-d]=coeff[d];
      return out;
    }
    if(kind==="parallel"){
      let coeff=Array.from({length:D+1},()=>Array(D+1).fill(0n));
      coeff[0][0]=1n;
      let scale=1n;
      for(const [i,t] of kids.entries()){
        scale*=factorial[t.n];
        const next=Array.from({length:D+1},()=>Array(D+1).fill(0n));
        for(let d=0;d<=D;d++)for(let a=0;a<=D;a++)if(coeff[d][a]){
          for(let e=0;e+d<=D&&e<=t.max;e++)for(let j=0;j+a<=D&&j<=t.max-e;j++){
            const b=t.max-e,r=t.n-b+j-Number(i===f);
            next[d+e][a+j]+=coeff[d][a]*Child[i][b]*choose(b,j)*(factorial[t.n]/factorial[r]);
          }
        }
        coeff=next;
      }
      for(let d=0;d<=D&&d<=max;d++){
        const b=max-d, exact=[];
        for(let a=0;a+d<=D&&a<=b;a++){
          const num=coeff[d][a]*factorial[n-b+a-Number(f!==undefined)];
          if(num%scale)throw Error("nonintegral parallel moment");
          let e=num/scale;
          for(let l=0;l<a;l++)e-=choose(b-l,a-l)*exact[l];
          if(e<0n)throw Error("negative parallel count");
          exact.push(e);out[b-a]+=e;
        }
      }
      return out;
    }
    const q=kids.length;
    vectors(kids.map(t=>Math.min(t.max,D)),d=>{
      if(d.reduce((x,y)=>x+y,0)>D)return;
      const b=kids.map((t,i)=>t.max-d[i]);
      const total=b.reduce((x,y)=>x+y,0);
      const weight=b.reduce((v,w,i)=>v*Child[i][w],1n);
      if(!weight)return;
      const caps=b.map((x,i)=>Math.min(x,D+Number(kids[i].max===kids[i].n-1)));
      const table=new Map;
      vectors(caps,a=>{
        const r=kids.map((t,i)=>t.n-b[i]+a[i]), p=words(Q,r,f);
        const mult=a.reduce((v,x,i)=>v*choose(b[i],x),weight);
        const exact=Array.from({length:q+1},(_,c)=>(p[c]??0n)*mult);
        vectors(a,l=>{
          if(l.every((x,i)=>x===a[i]))return;
          const old=table.get(l.join(","));
          const factor=a.reduce((v,x,i)=>v*choose(b[i]-l[i],x-l[i]),1n);
          for(let c=0;c<=q;c++)exact[c]-=old[c]*factor;
        });
        if(exact.some(x=>x<0n))throw Error("negative prime count");
        table.set(a.join(","),exact);
        const keep=total-a.reduce((x,y)=>x+y,0);
        for(let c=0;c<=q;c++)if(keep+c>=max-D&&exact[c])out[keep+c]+=exact[c];
      });
    });
    return out;
  }

  function expand(T){
    if(T.kind==="leaf")return [0];
    const acc=[],offsets=[];
    for(const child of T.kids){offsets.push(acc.length);for(const m of expand(child))acc.push(m<<offsets.at(-1));}
    for(let j=0;j<T.kids.length;j++)for(let i=0;i<T.kids.length;i++){
      const rel=T.kind==="series"?i<j:T.kind==="prime"&&Boolean(T.Q[j]&(1<<i));
      if(!rel)continue;
      const all=((1<<T.kids[i].n)-1)<<offsets[i];
      for(let k=0;k<T.kids[j].n;k++)acc[offsets[j]+k]|=all;
    }
    return acc;
  }
  function literal(P,first){
    const n=P.length,out=Array(n).fill(0n),F=(1<<n)-1;
    function walk(mask,last,b){
      if(mask===F){out[b]++;return;}
      for(let i=0;i<n;i++)if(!(mask&(1<<i))&&(P[i]&mask)===P[i]&&(mask||first===undefined||i===first)){
        walk(mask|(1<<i),i,b+Number(last>=0&&Boolean(P[i]&(1<<last))));
      }
    }
    walk(0,-1,0);return out;
  }
  let seed=81273;
  function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
  function make(n){
   if(n<2)return node("leaf");
   const prime=n>=4&&random(3)===0;
   const k=prime?4:2+random(Math.min(n,4)-1),sizes=Array(k).fill(1);
   for(let i=k;i<n;i++)sizes[random(k)]++;
   return node(prime?"prime":random(2)?"series":"parallel",sizes.map(make),prime?reach([0,0,3,2]):[]);
  }
  let nodes=0,checks=0,conditioned=0,p=0;
  function test(T){
   const g=expand(T), known=literal(g);
   if(T.max!==known.findLastIndex(x=>x>0n))throw Error("wrong optimum");
   if(T.kind==="prime")p++;
   for(let f=-1;f<(T.n<=6?T.n:2);f++){
    const first=f<0?undefined:f, truth=f<0?known:literal(g,first);
    for(const d of [0,1,2,T.n]){
     const seen=profile(T,d,first);
     if(seen.some((v,b)=>v!==(b>=T.max-d?truth[b]:0n)))throw Error("wrong histogram");
     checks++;if(f>=0)conditioned++;
    }
   }
   nodes++;
  }
  for(let n=1;n<=9;n++)for(let i=0;i<32;i++)test(make(n));
  return {nodes,checks,conditioned,primeRoots:p};
}

console.log(replay());
