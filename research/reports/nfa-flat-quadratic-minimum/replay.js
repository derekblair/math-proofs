function replay() {
  // upper triangular 3x3 with ones on the diagonal
  // A supplies all support; only the long edge can have a quadratic term.
  function matrixCase([a,b,c,d,e,f,g],constant,x) {
    return [a+b*x,c+d*x,e+f*x+g*x*x,constant];
  }
  function byTransfer(coeffs,constant,blocks) {
    let p0=1,p1=0,p2=0;
    for(const x of blocks) {
      const [a,c,e]=matrixCase(coeffs,constant,x);
      [p0,p1,p2]=[p0,p1+p0*a,p2+p1*c+p0*e];
    }
    return p2+constant;
  }
  function score([a,b,c,d,e,f,g],constant,blocks) {
    let out=constant;
    for(let i=0;i<blocks.length;++i) {
      out+=e+f*blocks[i]+g*blocks[i]**2;
      for(let j=0;j<i;++j)out+=(a+b*blocks[j])*(c+d*blocks[i]);
    }
    return out;
  }
  function normal([a,b,c,d,e,f,g],constant,blocks) {
    const k=blocks.length, base=constant+e*k+a*c*k*(k-1)/2;
    let result=base;
    let pref=0;
    blocks.forEach((x,i)=>{
      result+=g*x*x+x*(f+a*d*i+b*c*(k-i-1))+b*d*x*pref;
      pref+=x;
    });
    return result;
  }
  function degree([a,b,c,d,e,f,g]) {
    if(!g)return f?1:0;
    if(b*d)return 2;
    if(a*d||b*c)return 1.5;
    if(a*c)return 4/3;
    return 1;
  }
  function* sequences(length,prefix=[]) {
    if(!length){yield prefix;return;}
    for(let x=1;x<length;++x)yield* sequences(length-x-1,[...prefix,x]);
  }
  function fixedExampleOptimum(n) {
    // DP over the score sum_i (s_i^2+i*s_i), where each block costs s_i+1.
    let cur=Array(n+1).fill(Infinity);cur[0]=0;
    let best=Infinity;
    for(let i=1;i<=n/2;++i) {
      const next=Array(n+1).fill(Infinity);
      for(let prefix=2*i-2;prefix+2<=n;++prefix) {
        if(!Number.isFinite(cur[prefix]))continue;
        for(let x=1;x+prefix+1<=n;++x)
          next[x+prefix+1]=Math.min(next[x+prefix+1],cur[prefix]+x*x+i*x);
      }
      best=Math.min(best,next[n]);cur=next;
    }
    return best;
  }
  const candidates=[];
  for(let bits=0;bits<128;++bits) {
    const c=Array.from({length:7},(_,i)=>(bits>>i)&1);
    const [a,b,c0,d,e,f,g]=c;
    if((b&&!a)||(d&&!c0)||((f||g||a*c0)&&!e))continue;
    candidates.push(c);
  }
  let words=0,max=0,min=Infinity;
  const powers=new Set();
  for(const c of candidates) {
    powers.add(degree(c));
    for(let n=2;n<=21;++n) {
      let optimum=Infinity;
      for(const xs of sequences(n)) {
        const exact=byTransfer(c,1,xs);
        if(exact!==score(c,1,xs)||exact!==normal(c,1,xs))throw Error("count mismatch");
        optimum=Math.min(optimum,exact);++words;
      }
      const ratio=optimum/n**degree(c);max=Math.max(max,ratio);min=Math.min(min,ratio);
      if(!Number.isFinite(optimum)||ratio<0.08||ratio>8)throw Error("scaling mismatch");
    }
  }
  const example=[50,100,200,400,600].map(n=>{
    const value=fixedExampleOptimum(n);
    return {n,value,ratio:value/n**1.5};
  });
  return {matrixFamilies:candidates.length,words,powers:[...powers].sort(),min,max,example};
}

console.log(replay());
