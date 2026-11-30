function certify(){
  const S=10n**15n,N=20000;
  const ceil=(p,q)=>(p+q-1n)/q;
  const rat=(p,q)=>[p*S/q,ceil(p*S,q)];
  const mul=([a,b],[c,d])=>[a*c/S,ceil(b*d,S)];
  const add=([a,b],[c,d])=>[a+c,b+d];
  const inv=([a,b])=>[S*S/b,ceil(S*S,a)];
  const div=([a,b],c)=>[a/c,ceil(b,c)];
  function log1to2(a,b){
    const z=rat(a-b,a+b),y=mul(z,z);
    let pow=z,total=[0n,0n];
    for(let i=0;i<18;i++){total=add(total,div(pow,BigInt(2*i+1)));pow=mul(pow,y);}
    return [2n*total[0],2n*total[1]+1n];
  }
  const ln2=log1to2(2n,1n);
  function negLog(i){
    let j=i,k=0n;
    while(j<N){j*=2;++k;}
    const [a,b]=log1to2(BigInt(j),BigInt(N));
    return [k*ln2[0]-b,k*ln2[1]-a];
  }
  const grid=[];
  for(let i=0;i<=N;++i){
    const t=rat(BigInt(i),BigInt(N)), t2=mul(t,t);
    let H=[S,S];
    if(i>0&&i<N){
      const [a,b]=negLog(i);
      const [c,d]=mul(t2,[S+2n*a,S+2n*b]);
      H=[d>S?0n:S-d,S-c];
    }else if(i===N)H=[0n,0n];
    grid.push({H,U:[S-t2[1],S-t2[0]]});
  }
  function expNeg(X) {
    const Y=div(X,16n); if(Y[1]>3n*S)throw Error("exponential argument too large");
    let pow=[S,S],sum=[S,S];
    for(let i=1;i<=32;++i){pow=div(mul(pow,Y),BigInt(i));sum=add(sum,pow);}
    let v=inv([sum[0],sum[1]+1n]); for(let j=0;j<4;j++)v=mul(v,v); return v;
  }
  function integrate(r){
    const r2=rat(BigInt(r*r),1000000n),vals=grid.map(x=>expNeg(mul(r2,x.H)));
    let il=0n,ih=0n,jl=0n,jh=0n;
    for(let i=0;i<N;++i){
      il+=vals[i][0];ih+=vals[i+1][1];
      jl+=mul(vals[i],grid[i+1].U)[0];
      jh+=mul(vals[i+1],grid[i].U)[1];
    }
    const ni=BigInt(N),I=[il/ni,ceil(ih,ni)],J=[jl/ni,ceil(jh,ni)];
    const [dl,dh]=mul(r2,J);
    return {I,D:[S-2n*dh,S-2n*dl]};
  }
  const v=integrate(6280); const U=mul(mul(v.I,rat(628n,100n)),rat(399n,500n))[1]; if(U>=51204n*S/100000n)throw Error(String(U)); return String(U); }
console.log(certify());
