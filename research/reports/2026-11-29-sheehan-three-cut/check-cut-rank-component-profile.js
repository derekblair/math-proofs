"use strict";

function replayCutRankProfiles(){
  const seq=n=>Array.from({length:n},(_,i)=>i);
  let seed=2026120220;
  const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
  const assert=(ok,data)=>{if(!ok)throw Error(JSON.stringify(data));};
  const pivot=x=>31-Math.clz32(x);
  function basis(vectors){
    const a=[];
    for(let x of vectors){
      for(let i=a.length-1;i>=0;i--)if(a[i]&&(x&(1<<i)))x^=a[i];
      if(!x)continue;
      const p=pivot(x);a[p]=x;
      for(let i=p+1;i<a.length;i++)if(a[i]&(1<<p))a[i]^=x;
    }
    return a.filter(Boolean);
  }
  function residue(x,b){
    for(let i=b.length-1;i>=0;i--)if(x&(1<<pivot(b[i])))x^=b[i];
    return x;
  }
  function intersection(a,b){
    const residues=[],lift=[],result=[];
    for(let g of a){
      let x=residue(g,b);
      for(let i=residues.length-1;i>=0;i--)if(residues[i]&&(x&(1<<i))){x^=residues[i];g^=lift[i];}
      if(x){const p=pivot(x);residues[p]=x;lift[p]=g;}
      else if(g)result.push(g);
    }
    return basis(result);
  }
  function coordinates(x,b){
    let y=0;
    for(let i=b.length-1;i>=0;i--)if(x&(1<<pivot(b[i]))){x^=b[i];y|=1<<i;}
    assert(!x,{x,b});
    return y;
  }
  function blades(v){
    let sets=[{p:new Set([0]),degree:0}];
    for(const x of v)sets=sets.concat(sets.map(({p,degree})=>{
      const q=new Set;
      for(const j of p)for(let m=x;m;m&=m-1){
        const b=m&-m;if(j&b)continue;
        if(q.has(j|b))q.delete(j|b);else q.add(j|b);
      }
      return {p:q,degree:degree+1};
    }));
    return sets.map(({p,degree})=>[degree,[...p].reduce((s,x)=>s|(1n<<BigInt(x)),0n)]);
  }
  function add(v,base){
    for(const [p,b] of base)if(v&(1n<<BigInt(p)))v^=b;
    if(!v)return false;
    const p=v.toString(2).length-1;base.push([p,v]);return true;
  }
  let cases=0,literalChoices=0,rankBins=0,thresholds=0,merges=0,retains=0,deficient=0,maxWidth=0;
  for(let trial=0;trial<280;trial++){
    const k=3+rnd(7),sizes=seq(k).map(()=>1+rnd(3));
    const G=[],owner=[];
    let N=0;
    sizes.forEach((s,i)=>{G.push(seq(s).map(()=>{owner[N]=i;return N++;}));});
    const cols=seq(N).map(()=>0);
    for(let i=0;i<N;i++)for(let j=i;j<N;j++)if((owner[i]===owner[j]||Math.abs(owner[i]-owner[j])<=1+(trial%3))&&rnd(3)===0){
      cols[i]|=1<<j;cols[j]|=1<<i;
    }
    const options=G.map((g,i)=>{
      const both=[{v:g.map(j=>1<<j),cost:0,flag:0,count:1n},{v:g.map(j=>cols[j]),cost:BigInt(rnd(1000000))-500000n,flag:1,count:1n}];
      both[0].cost=0n;
      return (trial+i)%11===0?[both[1]]:(trial+i)%13===0?[both[0]]:both;
    });
    const empty={v:[],cost:0n,flag:0,count:1n};
    const join=(x,y)=>({v:basis(x.v.concat(y.v)),cost:x.cost+y.cost,flag:x.flag|y.flag,count:x.count*y.count});
    function sub(l,r){
      const region=options.slice(l,r), outside=options.slice(0,l).concat(options.slice(r));
      const UV=xs=>basis(xs.flatMap(set=>set.flatMap(o=>o.v)));
      const out=UV(outside), bd=intersection(UV(region),out);
      maxWidth=Math.max(maxWidth,bd.length);
      let cnt, reps;
      if(r===l+1){cnt=options[l].map(x=>({...x,v:basis(x.v)}));reps=cnt;}
      else{
        const middle=(l+r)>>1, [L,M]=sub(l,middle),[R,P]=sub(middle,r);
        cnt=L.flatMap(a=>R.map(b=>join(a,b)));reps=M.flatMap(a=>P.map(b=>join(a,b)));
      }
      const signature=o=>intersection(o.v,out);
      const counts=new Map;
      for(const o of cnt){
        const q=signature(o), key=JSON.stringify([o.flag,o.v.length,q]);
        const old=counts.get(key);
        if(old){old.count+=o.count;merges++;}
        else counts.set(key,{...o});
      }
      const retained=[], bases=new Map;
      for(const o of reps.sort((a,b)=>a.cost===b.cost?0:a.cost<b.cost?-1:1)){
        const w=signature(o), coord=w.map(x=>coordinates(x,bd));
        let hit=false;
        for(const [j,v] of blades(coord)){
          const key=JSON.stringify([o.flag,o.v.length,w.length,j]);
          if(!bases.has(key))bases.set(key,[]);
          if(add(v,bases.get(key)))hit=true;
        }
        if(hit){retained.push(o);retains++;}
      }
      return [[...counts.values()],retained];
    }
    const [counts,retained]=sub(0,k);
    const literal=options.reduce((partial,os)=>partial.flatMap(a=>os.map(b=>join(a,b))),[empty]);
    // Independently enumerate group masks and reduce the principal rows by
    // forward row operations, not the span/join code used by the profile DP.
    const cross=new Map();
    for(let mask=0;mask<(1<<k);mask++){
      let cost=0n,ok=true; const picked=[];
      for(let i=0;i<k;i++){
        const flag=mask>>i&1,o=options[i].find(o=>o.flag===flag);
        if(!o){ok=false;break;}
        cost+=o.cost;if(flag)picked.push(...G[i]);
      }
      if(!ok)continue;
      const rows=picked.map(i=>picked.map(j=>(cols[i]>>j)&1));let rk=0;
      for(let col=0;col<picked.length;col++){
        let z=rk;while(z<rows.length&&!rows[z][col])z++;
        if(z===rows.length)continue;
        [rows[z],rows[rk]]=[rows[rk],rows[z]];
        for(let l=rk+1;l<rows.length;l++)if(rows[l][col])
          for(let c=col;c<rows.length;c++)rows[l][c]^=rows[rk][c];
        rk++;
      }
      const tag=JSON.stringify([Number(mask!==0),N-picked.length+rk,cost.toString()]);
      cross.set(tag,(cross.get(tag)||0)+1);
    }
    for(const o of literal){
      const tag=JSON.stringify([o.flag,o.v.length,o.cost.toString()]);
      const m=cross.get(tag)||0; assert(m>0,{trial,tag});
      if(m===1)cross.delete(tag);else cross.set(tag,m-1);
    }
    assert(!cross.size,{trial,residual:cross.size});
    literalChoices+=literal.length;
    function count(list,f,d){return list.reduce((s,x)=>s+(x.flag===f&&x.v.length===d?x.count:0n),0n);}
    function opt(list,f,d){return list.filter(x=>x.flag===f&&x.v.length>=d).reduce((s,x)=>s===null||x.cost<s?x.cost:s,null);}
    for(let f=0;f<2;f++)for(let d=0;d<=N;d++){
      assert(count(counts,f,d)===count(literal,f,d),{trial,f,d,N});
      assert(opt(retained,f,d)===opt(literal,f,d),{trial,f,d,N,width:maxWidth});
      rankBins++;thresholds++;
      if(f===1&&d<N&&count(literal,f,d)>0n)deficient++;
    }
    cases++;
  }
  return {cases,literalChoices,rankBins,thresholds,merges,retains,deficient,maxWidth};
}
const results = replayCutRankProfiles();
console.log(JSON.stringify(results, null, 2));
