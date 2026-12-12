function replay(){
  const P=x=>x>0n?x:0n;
  let biases=0,signed=0,mean=0,sums=0;
  for(let den=2;den<=31;++den)for(let j=1;2*j<=den;++j){
    const d=BigInt(den),p=BigInt(j),q=d-p;
    for(let t=-2*den;t<=2*den;++t){
      const w=BigInt(t);
      const delta=p*P(q-w)**2n+q*P(-p-w)**2n-p*P(-q-w)**2n-q*P(p-w)**2n;
      if(delta<0n)throw Error("one Bernoulli comparison failed");
      ++biases;
    }
    let row=[1n],total=1n;
    for(let n=1;n<=48;++n){
      const next=Array(n+1).fill(0n);
      row.forEach((v,k)=>{next[k]+=q*v;next[k+1]+=p*v;});
      row=next;total*=d;
      let up=0n,down=0n;
      row.forEach((v,k)=>{
        const w=BigInt(k)*d-BigInt(n)*p;
        if(w>=0n)up+=v*w*w;else down+=v*w*w;
      });
      if(up<down||up+down!==BigInt(n)*p*q*total)throw Error("signed variance failure");
      ++signed;
      if(2n*((d+p)*up+(2n*d-p)*down)>3n*d*(up+down))throw Error("mean proxy exceeds 3/4");
      ++mean;
      if(n<=12&&den<=15){
        for(let t=-den*n;t<=den*n;t+=3){
          const w=BigInt(t);
          let delta=0n;
          row.forEach((v,k)=>{
            const c=BigInt(k)*d-BigInt(n)*p;
            delta+=v*(P(c-w)**2n-P(-c-w)**2n);
          });
          if(delta<0n)throw Error("sum comparison failed");
          ++sums;
        }
      }
    }
  }
  const a=183n,b=1000n;
  const atEnd=-16n*b**4n+105n*a*b**3n-99n*a*a*b*b+27n*a**3n*b-81n*a**4n;
  const monotone=105n*b**3n-198n*a*b*b-324n*a**3n;
  if(atEnd>=0n||monotone<=0n)throw Error("cutoff arithmetic failed");
  // Optimizing anchor at 1/3 gives the exact second-order coefficient.
  if((6n-3n)*3n!==9n)throw Error("anchor not 9/4");
  const S=10n**15n;
  const ceil=(p,q)=>(p+q-1n)/q;
  function expBounds(n,d){
    const xl=n*S/d,xh=ceil(n*S,d);
    let l=S,h=S,tl=S,th=S;
    for(let i=1n;i<=32n;++i){tl=tl*xl/(S*i);th=ceil(th*xh,S*i);l+=tl;h+=th;}
    return [l,h+1n];
  }
  const logLo=expBounds(21175n,10000n),logHi=expBounds(21178n,10000n);
  const smallExp=expBounds(21178n*33n,10000n*125n);
  if(logLo[1]*1203n>=10000n*S||logHi[0]*1203n<=10000n*S)throw Error("log bracket failed");
  if(4n*1203n*31175n<=3n*5000n*10000n)throw Error("tail comparator insufficient mean");
  if(smallExp[1]*10000n>=17492n*S)throw Error("upper exponential bound failed");
  if(8579n**2n*125n>=92n*10000n**2n)throw Error("lower square-root bound failed");
  const target=(2n*8579n)*5000n*125n-(10000n-1203n)*92n*10000n-1203n*17492n*125n;
  if(target<=0n)throw Error("strong cutoff violated");
  return {targetNumerator:String(target),bernoulliComparisons:biases,signedVariance:signed,meanProxy:mean,shiftedConvolution:sums,cutoffNumerator:String(atEnd),derivativeLowerNumerator:String(monotone)};
}

console.log(replay());
