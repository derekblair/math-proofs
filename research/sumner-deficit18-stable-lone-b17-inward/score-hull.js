const records=[];
let total=0;
for(let n=35;n<=42;n++)for(const Q of [2*n-4,2*n-3]){
 let profiles=0, possible=0, maxMargin=null;
 const A=n-2;
 for(let m=A;m<=40;m++){
  const all=Q*m-Q*(Q-1)/2;
  for(let K=0;K*(m-16)<=all;K++){
   const H=Q-K;
   if(H<=0)throw Error('no outsider');
   const hull=[];
   for(let z=0;z<=m;z++){
    const a=m-z;
    // Failure at every candidate forces ≤K−F(a)−1 arrows from low set.
    const c=(a<A)?K:K-2*a+51;
    if(c<0)continue;
    const cur=[z,c];
    while(hull.length>=2){
     const [v,y]=hull.at(-2),[w,t]=hull.at(-1);
     if((t-y)*(z-w)>(c-t)*(w-v))break;
     hull.pop();
    }
    hull.push(cur);
   }
   if(!hull.length)continue;
   const Rmax=all-K*(m-16);
   let b=0;
   for(let R=0;R<=Rmax;R++){
    const target=m*K-all+R-K*(K-1)/2;
    if(target<0||target>H*K)continue;
    profiles++;
    if(R<H*hull[0][0] || R>H*hull.at(-1)[0])continue;
    while(b+1<hull.length && H*hull[b+1][0]<R)b++;
    let num,den;
    if(b+1===hull.length){num=H*hull[b][1];den=1;}
    else {
     const [x,y]=hull[b],[u,v]=hull[b+1];den=u-x;
     num=H*y*den+(v-y)*(R-H*x);
    }
    if(target*den<=num)throw Error(JSON.stringify({n,Q,m,K,R,target,num,den,hull}));
    possible++;maxMargin=Math.min(maxMargin??Infinity,target*den-num);
   }
  }
 }
 records.push([n,Q,profiles,possible,maxMargin]);total+=profiles;
}
console.log(JSON.stringify({records,total}));
console.log('SUMNER-D18-STABLE-LONE-B17-PROTECTED-LOW-HULL-FULL-PASS');
