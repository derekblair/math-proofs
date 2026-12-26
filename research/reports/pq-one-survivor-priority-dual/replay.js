function replay() {
  const product=axes=>axes.reduce((r,axis)=>r.flatMap(pre=>axis.map(a=>[...pre,a])),[[]]);
  const comp=x=>x.reduce((s,a)=>s+a,0);
  const sum=x=>x.reduce((s,a)=>s+a,0n);
  function cells(rows) {
    let id=0;
    return rows.flatMap((row,i)=>row.map((mass,a)=>({mass:BigInt(mass),i,a,id:id++})));
  }
  function greedy(rows,order) {
    const cdf=rows.map(()=>0n);
    const denom=rows.map(r=>BigInt(comp(r)));
    const counts=Array(order.length).fill(0n);
    let weight=1n,zeros=rows.length;
    for(const {mass,i,id} of order) {
      const old=cdf[i];
      const others=old===0n?(zeros===1?weight:0n):(zeros===0?weight/old:0n);
      counts[id]=mass*others;
      if(old===0n&&mass>0n){--zeros;weight*=mass;}
      else if(old>0n)weight=weight/old*(old+mass);
      cdf[i]+=mass;
    }
    if(sum(counts)!==denom.reduce((p,x)=>p*x,1n))throw Error("winner mass not one");
    return counts;
  }
  function direct(rows,order,prices) {
    const all=cells(rows);const inds=rows.map((_,i)=>all.filter(x=>x.i===i));
    const counts=order.map(()=>0n), rank=new Map(order.map((s,i)=>[s.id,i]));
    let value=0n,atoms=0;
    for(const atom of product(inds)){
      const mass=atom.reduce((p,x)=>p*x.mass,1n);
      const winner=atom.reduce((pick,x)=>rank.get(x.id)>rank.get(pick.id)?x:pick);
      counts[winner.id]+=mass;
      value+=mass*BigInt(Math.max(...atom.map(d=>prices[d.id])));
      ++atoms;
    }
    return {counts,value,atoms};
  }
  const permutations=a=>a.length?a.flatMap((p,i)=>permutations([...a.slice(0,i),...a.slice(i+1)]).map(v=>[p,...v])):[[]];
  const subsets=(a,k,i=0)=>!k?[[]]:a.slice(i,a.length-k+1).flatMap((x,p)=>subsets(a,k-1,i+p+1).map(s=>[x,...s]));
  function det(m) {
    if(m.length===1)return m[0][0];
    return sum(m[0].map((x,j)=>(j%2?-1n:1n)*x*det(m.slice(1).map(row=>row.filter((_,k)=>k!==j)))));
  }
  function certificate(){
    const rows=[[13,7],[7,3]];
    const c=cells(rows),cols=permutations(c).map(order=>({order,v:greedy(rows,order)}));
    const target=Array(4).fill(50n);
    for(const picked of subsets(cols,4)){
      const matrix=c.map((_,i)=>picked.map(p=>p.v[i]));
      const den=det(matrix);
      if(!den)continue;
      const nums=c.map((_,i)=>det(matrix.map((row,j)=>row.map((m,k)=>k===i?target[j]:m))));
      if(nums.some(x=>x*den<0n))continue;
      const ds=den<0n?-den:den;
      const ns=nums.map(x=>den<0n?-x:x);
      if(sum(ns)!==ds)throw Error("bad convex weights");
      if(c.some((_,i)=>sum(picked.map((p,j)=>p.v[i]*ns[j]))!==target[i]*ds))throw Error("bad exact target");
      return picked.flatMap(({order,v},j)=>!ns[j]?[]:[{
        ascending:order.map(x=>x.id), column:v.map(String), num:String(ns[j]),den:String(ds)
      }]);
    }
    throw Error("perfect example could not be decomposed");
  }

  function bounds() {
    // Rational split near the published irrational stationary point.
    const rows=[[9,9,2],[8,1,1]], dw=2000000n, scale=10n**12n;
    const a=1154688n;
    const masses=[[a/2n,a/2n,dw/10n],[dw*72n/100n-a,dw*9n/100n,dw*9n/100n]];
    if(sum(masses.flat())!==dw)throw Error("loss of split mass");
    function root(x){
      let low=0n,high=x+1n;
      while(high-low>1n){
        const m=(high+low)/2n;
        if(m*m<=x)low=m;else high=m;
      }
      return low;
    }
    const lows=masses.map(row=>row.map(x=>root(x*scale*scale/dw)));
    const p=lows.flatMap(row=>row.map(x=>{
      const num=(sum(row)+3n)*scale,den=3n*x;
      return (num+den-1n)/den;
    }));
    for(let i=0;i<2;++i){
      const [x,y,z]=p.slice(3*i,3*i+3);
      if(scale*(x*y+x*z+y*z)>3n*x*y*z)throw Error("dual constraint violated");
    }
    const order=cells(rows).sort((a,b)=>p[a.id]===p[b.id]?a.id-b.id:(p[a.id]<p[b.id]?-1:1));
    const up=sum(greedy(rows,order).map((x,i)=>x*p[i]));
    const low=sum(lows.map(row=>sum(row)**2n));
    const loDen=3n*scale*scale,upDen=200n*scale;
    if(up*loDen<low*upDen||(up*loDen-low*upDen)*1000000n>upDen*loDen)throw Error("bad primal-dual bracket");
    return {lower:Number(low)/Number(loDen),upper:Number(up)/Number(upDen)};
  }

  let seed=79312;
  function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>13)%n;}
  let samples=0,atoms=0,perturbations=0,graphs=0;
  for(let i=0;i<1000;++i){
    const rows=Array.from({length:1+rng(5)},()=>Array.from({length:2+rng(3)},()=>rng(8)));
    rows.forEach(r=>{if(!comp(r))r[0]=1;});
    const c=cells(rows);
    const p=c.map(()=>rng(50)), order=[...c].sort((a,b)=>p[a.id]-p[b.id]||a.id-b.id);
    const g=greedy(rows,order), literal=direct(rows,order,p);
    if(g.some((x,i)=>x!==literal.counts[i]))throw Error("winner mismatch");
    if(sum(g.map((x,i)=>x*BigInt(p[i])))!==literal.value)throw Error("objective mismatch");
    for(let j=0;j<5;++j){
      const q=c.map(()=>rng(50)), qq=[...c].sort((a,b)=>q[a.id]-q[b.id]||a.id-b.id);
      const value=sum(greedy(rows,qq).map((x,i)=>x*BigInt(q[i])));
      if(value<sum(g.map((x,i)=>x*BigInt(q[i]))))throw Error("invalid subgradient");
      ++perturbations;
    }
    atoms+=literal.atoms;++samples;
  }
  for(let n=2;n<=5;++n){
    const e=[];for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)e.push([i,j]);
    for(let m=0;m<(1<<e.length);++m) {
      const edges=e.filter((_,j)=>m>>j&1);
      let count=0,score=0;
      for(let z=0;z<(1<<n);++z){
        const active=edges.some(([i,j])=>(z>>i&1)&&(z>>j&1));
        if(!active)++count;
        let price=1;
        for(let l=0;l<e.length;++l){
          const [a,b]=e[l];
          price=Math.max(price,1+Number(Boolean((m>>l&1)&&(z>>a&1)&&(z>>b&1))));
        }
        score+=price;
      }
      if(score!==2*(1<<n)-count)throw Error("incorrect two-survivor reduction");
      ++graphs;
    }
  }
  return {samples,atoms,perturbations,graphs,certificate:certificate(),bounds:bounds()};
}

console.log(replay());
