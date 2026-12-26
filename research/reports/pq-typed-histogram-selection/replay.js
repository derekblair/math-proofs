function replay() {
  const partitions=(n,b)=>b===1?[[n]]:Array.from({length:n+1},(_,i)=>i).flatMap(i=>partitions(n-i,b-1).map(x=>[i,...x]));
  const product=axes=>axes.reduce((r,axis)=>r.flatMap(pre=>axis.map(a=>[...pre,a])),[[]]);
  const sum=a=>a.reduce((s,x)=>s+x,0n);
  const factorial=n=>{let p=1n;for(let i=2;i<=n;++i)p*=BigInt(i);return p;};
  const multi=c=>factorial(c.reduce((s,x)=>s+x,0))/c.reduce((p,x)=>p*factorial(x),1n);
  const pow=(x,y)=>BigInt(x)**BigInt(y);
  function network(n) {
    const adj=Array.from({length:n},()=>[]);
    function add(a,b,c) {
      const fi=adj[a].length,bi=adj[b].length;
      adj[a].push({v:b,inv:bi,c});adj[b].push({v:a,inv:fi,c:0n});
    }
    function max(s,t) {
      let total=0n;
      while(true){
        const prev=Array(n).fill(-1),from=Array(n).fill(-1),q=[s];from[s]=s;
        for(let i=0;i<q.length&&from[t]<0;++i)
          adj[q[i]].forEach((e,j)=>{if(e.c>0n&&from[e.v]<0){from[e.v]=q[i];prev[e.v]=j;q.push(e.v);}});
        if(from[t]<0)return total;
        let delta=null;
        for(let v=t;v!==s;v=from[v]){
          const c=adj[from[v]][prev[v]].c;
          if(delta===null||c<delta)delta=c;
        }
        for(let v=t;v!==s;v=from[v]){
          const e=adj[from[v]][prev[v]];e.c-=delta;adj[v][e.inv].c+=delta;
        }
        total+=delta;
      }
    }
    return {add,max};
  }
  function comp(xs) {return xs.reduce((s,x)=>s+x,0);}
  function coords(types) {return types.flatMap(({multiplicity},r)=>Array(multiplicity).fill(r));}
  function group(w) {
    const uniq=[...new Set(w)];
    return uniq.map(x=>({mass:x*w.filter(y=>x===y).length, size:w.filter(y=>x===y).length}));
  }
  function selections(types,k) {
    const r=coords(types);
    return Array.from({length:1<<r.length},(_,a)=>r.map((_,i)=>i).filter(i=>(a>>i)&1))
      .filter(a=>a.length===k).map(s=>({s,h:types.map((_,i)=>s.filter(j=>r[j]===i).length)}));
  }
  function denominator(types){return types.reduce((a,t)=>a*pow(comp(t.weights),t.multiplicity),1n);}
  function td(types){return types.reduce((a,t)=>a*pow(t.weights.length,t.multiplicity),1n);}
  function labelled(types,k,profiles,piDen) {
    const pos=coords(types), choose=selections(types,k);
    const atoms=product(pos.map(r=>types[r].weights.map((_,j)=>j)));
    const setCount=types.reduce((a,t)=>a*pow(2,t.multiplicity),1n);
    // The common demand denominator uses n_r! to cover every product of binomial counts.
    const setDiv=types.reduce((a,t)=>a*factorial(t.multiplicity),1n);
    const dp=denominator(types), dd=td(types)*BigInt(piDen)*setDiv;
    const ends=[];
    for(const {s,h} of choose) {
      const lam=profiles.get(h.join(","))??0;
      if(!lam)continue;
      const countSets=BigInt(choose.filter(x=>x.h.join(",")===h.join(",")).length);
      if(countSets>setCount||setDiv%countSets)throw Error("invalid set count");
      const q=s.reduce((a,i)=>a*BigInt(types[pos[i]].weights.length),1n);
      for(const y of product(s.map(i=>types[pos[i]].weights.map((_,j)=>j))))
        ends.push({s,y,need:BigInt(lam)*dd/(BigInt(piDen)*countSets*q)*dp});
    }
    const graph=network(2+atoms.length+ends.length), start=atoms.length+ends.length,end=start+1,total=dp*dd;
    atoms.forEach((a,i)=>{
      graph.add(start,i,a.reduce((p,x,j)=>p*BigInt(types[pos[j]].weights[x]),dd));
      ends.forEach(({s,y},j)=>{if(s.every((v,z)=>a[v]===y[z]))graph.add(i,atoms.length+j,total);});
    });
    ends.forEach(({need},j)=>graph.add(atoms.length+j,end,need));
    return graph.max(start,end)===total;
  }
  function hist(types,counts) {
    return product(types.map((t,i)=>partitions(counts[i],group(t.weights).length)));
  }
  function lattice(types,k,profiles,piDen) {
    const n=types.map(t=>t.multiplicity), classes=types.map(t=>group(t.weights));
    const cells=hist(types,n).map(c=>({c,weight:c.reduce((p,row,r)=>p*multi(row)*row.reduce((s,x,j)=>s*pow(classes[r][j].mass,x),1n),1n)}));
    const dp=denominator(types),dd=td(types)*BigInt(piDen),total=dp*dd;
    const layouts=product(n.map(x=>Array.from({length:x+1},(_,i)=>i))).filter(h=>comp(h)>=k);
    const nodes=layouts.flatMap(h=>hist(types,h).map(c=>({h,c})));
    const key=c=>c.map(x=>x.join(",")).join("|");
    const id=new Map(nodes.map(({c},i)=>[key(c),i]));
    const s=nodes.length,t=s+1,graph=network(nodes.length+2);
    for(const {c,weight} of cells)graph.add(s,id.get(key(c)),weight*dd);
    nodes.forEach(({h,c},i)=>{
      if(comp(h)>k) c.forEach((r,a)=>r.forEach((v,b)=>{
        if(!v)return;
        const d=c.map(v=>[...v]);--d[a][b];graph.add(i,id.get(key(d)),total);
      }));
      else {
        const lam=profiles.get(h.join(","))??0;
        if(!lam)return;
        const v=c.reduce((p,row,r)=>p*multi(row)*row.reduce((s,x,j)=>s*pow(classes[r][j].size,x),1n),1n);
        const denom=BigInt(piDen)*h.reduce((a,x,j)=>a*pow(types[j].weights.length,x),1n);
        graph.add(i,t,BigInt(lam)*v*dd/denom*dp);
      }
    });
    return graph.max(s,t)===total;
  }
  function peeling(types,h) {
    const n=types.map(t=>t.multiplicity),classes=types.map(t=>group(t.weights));
    const sources=hist(types,n).map(c=>({c,weight:c.reduce((p,row,r)=>p*multi(row)*row.reduce((s,x,j)=>s*pow(classes[r][j].mass,x),1n),1n)}));
    const sinks=hist(types,h).map(d=>({d,weight:d.reduce((p,row,r)=>p*multi(row)*row.reduce((s,x,j)=>s*pow(classes[r][j].size,x),1n),1n)}));
    const m=sinks.length,max=(1<<m)-1;
    const neighbor=sources.map(({c})=>sinks.reduce((mask,{d},i)=>d.every((row,r)=>row.every((x,j)=>x<=c[r][j]))?mask|(1<<i):mask,0));
    const us=Array(1<<m).fill(0n),rs=Array(1<<m).fill(0n);
    for(let a=1;a<=max;++a){
      us[a]=sum(sinks.filter((_,i)=>(a>>i)&1).map(x=>x.weight));
      rs[a]=sum(sources.filter((_,i)=>a&neighbor[i]).map(x=>x.weight));
    }
    let prefix=0,prior=null,step=0,zero=0;
    const wd=Array(m);
    while(prefix!==max){
      let num=null,den=null,best=0;
      for(let b=1;b<=max;++b)if(!(b&prefix)){
        const a=rs[prefix|b]-rs[prefix],u=us[b];
        if(num===null||a*den<num*u){num=a;den=u;best=b;}
        else if(a*den===num*u)best|=b;
      }
      if(num*us[best]!==den*(rs[prefix|best]-rs[prefix]))throw Error("no joint minimizer");
      if(prior && prior[0]*den>=num*prior[1])throw Error("not monotone");
      prior=[num,den];
      if(num===0n)++zero;
      for(let i=0;i<m;++i)if((best>>i)&1)wd[i]=[num*sinks[i].weight,den];
      prefix|=best;++step;
    }
    for(let a=1;a<=max;++a){
      let v=0n,g=1n;
      for(let i=0;i<m;++i)if((a>>i)&1){const [p,q]=wd[i];v=v*q+p*g;g*=q;}
      if(v>rs[a]*g||(a===max&&v!==rs[a]*g))throw Error("Hall violation after peeling");
    }
    // Split by exact chord slopes independently of the minimum-density recursion.
    const chord=Array(m);let cuts=0;
    function divide(a,b){
      ++cuts;
      const num=rs[b]-rs[a],den=us[b]-us[a];
      let best=0n, chosen=a;
      const free=b^a;
      for(let t=free;;t=(t-1)&free){
        const score=(rs[a|t]-rs[a])*den-num*us[t];
        if(score<best){best=score;chosen=a|t;}
        else if(score===best)chosen|=t;
        if(!t)break;
      }
      if(best===0n){
        for(let i=0;i<m;++i)if((free>>i)&1)chord[i]=[num*sinks[i].weight,den];
      }else{divide(a,chosen);divide(chosen,b);}
    }
    divide(0,max);
    if(cuts>2*m-1)throw Error('too many cuts');
    for(let i=0;i<m;++i)if(wd[i][0]*chord[i][1]!==wd[i][1]*chord[i][0])throw Error('chord mismatch');
    // Each assigned coordinate must fit its one-cell coverage bound.
    for(let i=0;i<m;++i){
      let load=0n;
      for(let j=0;j<neighbor.length;++j)if((neighbor[j]>>i)&1)load+=sources[j].weight;
      if(wd[i][0]>load*wd[i][1])throw Error("infeasible coordinate");
    }
    return {m,step,zero,cuts};
  }
  let seed=49221;
  function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>11)%n;}
  let comparisons=0, feasible=0, checks=0,bands=0,zero=0,cuts=0;
  for(let trial=0;trial<150;++trial){
    const types=Array.from({length:1+rng(2)},()=>({
      multiplicity:1+rng(2),weights:Array.from({length:2+rng(2)},()=>rng(5))
    }));
    types.forEach(t=>{if(!comp(t.weights))t.weights[0]=1;});
    const n=types.map(t=>t.multiplicity),k=1+rng(comp(n));
    const profiles=product(n.map(x=>Array.from({length:x+1},(_,i)=>i))).filter(h=>comp(h)===k);
    const weights=profiles.map(()=>rng(4));if(!comp(weights))weights[0]=1;
    const p=new Map(profiles.map((h,i)=>[h.join(","),weights[i]]));
    const lit=labelled(types,k,p,comp(weights)), orbit=lattice(types,k,p,comp(weights));
    if(lit!==orbit)throw Error("labeled and orbit disagree");
    ++comparisons;if(orbit)++feasible;
    const h=profiles[rng(profiles.length)];
    if(hist(types,h).length<=13){
      const result=peeling(types,h);checks+=2**result.m-1;bands+=result.step;zero+=result.zero;cuts+=result.cuts;
    }
  }
  const mixed=[{multiplicity:1,weights:[13,7]},{multiplicity:1,weights:[7,3]}];
  const flexible=lattice(mixed,1,new Map([["1,0",1],["0,1",1]]),2);
  const fixed=["1,0","0,1"].map(key=>lattice(mixed,1,new Map([[key,1]]),1));
  if(!flexible||fixed.some(Boolean))throw Error("mixing example incorrect");
  return {comparisons,feasible,exactHallPeelingChecks:checks,bands,zero,cuts,mixing:{flexible,fixed}};
}

console.log(replay());
