let seed=8771;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
let hingeChecks=0;
for(let a=-15;a<=15;a++)for(let b=-15;b<=15;b++)for(let f=-15;f<=15;f++){
  let p=x=>Math.max(x,0);
  if(p(b-a)**2>(p(f-a)+b-f)**2||p(a-f)**2>p(a-b)**2+2*p(a-f)*(b-f))throw Error("hinge");
  hingeChecks+=2;
}
let fixtures=0,qualifies=0,newQualifies=0;
for(let t=0;t<3000;t++){
  let d=2+Math.floor(rnd()*12),n=d+2,pre=Array(n).fill(0);
  for(let i=2;i<n;i++)for(let j=i+1;j<n;j++)if(rnd()<.25)pre[j]|=1<<i;
  for(let j=2;j<n;j++){if(rnd()<.4)pre[j]|=1;if(rnd()<.4)pre[j]|=2;}
  function count(p,start=0){
    let dp=Array(1<<n).fill(0n);dp[start]=1n;
    for(let m=start;m<dp.length;m++)if(dp[m])for(let j=0;j<n;j++)if(!(m>>j&1)&&!(p[j]&~m))dp[m|1<<j]+=dp[m];
    return dp.at(-1);
  }
  let f=count(pre,1),g=count(pre,2),pa=pre.slice(),pb=pre.slice();pa[1]|=1;pb[0]|=2;
  let A=count(pa),B=count(pb);
  if(36n*g<=37n*f){qualifies++;if(B>=2n*A)throw Error("new near tie failure");if(40n*g>41n*f)newQualifies++}
  if(36n*f<=37n*g){qualifies++;if(A>=2n*B)throw Error("symmetric failure");if(40n*f>41n*g)newQualifies++}
  fixtures++;
}
// Exact rational bounds independently checked with BigInt.
const z=76429n,D=100000n,m=312139n,M=900000n,cv=12831n,el=37795n;
if(18n*(D-z)**2n<=D**2n||36n*100000n*m!==37n*M*100000n+3n*M*100000n-36n*z*M)throw Error("z or m");
if(cv**2n*36n**2n*M**2n<=D**2n*(2n*37n*m*M-36n*m**2n))throw Error("cov");
if((37n**2n*(D-el)+cv*36n**2n)*(2n*D**2n)>=36n**2n*z*(2n*D**2n+(D-z)**2n))throw Error("final");
let fact=k=>{let f=1n;for(let i=1n;i<=k;i++)f*=i;return f},num=0n;
for(let i=0n;i<=9n;i++)num+=(-1n)**i*36n**i*37n**(9n-i)*(fact(9n)/fact(i));
if(D*num<=el*37n**9n*fact(9n))throw Error("Taylor");
console.log({hingeChecks,fixtures,qualifies,newQualifies,status:"PASS"});
