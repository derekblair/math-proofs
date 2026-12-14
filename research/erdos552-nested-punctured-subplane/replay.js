// Run with Node.js.
const must=(ok,label)=>{if(!ok)throw Error(label);};
const range=n=>Array.from({length:n},(_,i)=>i);
const reported=[0,0,1,3,4,6,7,9,11,13,16,18,21,24,27,30,33,36,39,42,46,50];
const stats={arithmetic:0,exhaustiveSubsets:0,nestedTraceRows:0,orbitWitnesses:[]};
for(let p=256;p<=750;p++)for(let s=1;s<=p;s++){
 must((p-12)**2>=32*p&&12*p<=p*p/4,"preliminary t bounds");
 const t=8*s+1;
 const boundCoefficient=p*p/2-(3*p+0.5);
 must(boundCoefficient*t>2*s*p*p+(p+1)/2,"linear t bound");
 stats.arithmetic++;
}
function field(q,modulus){
 function mul(a,b){let c=0;for(;b;b>>=1){if(b&1)c^=a;a<<=1;if(a&q)a^=modulus;}return c;}
 const pts=[];
 for(const x of range(q))for(const z of range(q))pts.push([x,1,z]);
 for(const z of range(q))pts.push([1,0,z]);
 pts.push([0,0,1]);
 function edge(x,y){
   const a=pts[x],b=pts[y];
   return x!==y&&(mul(a[0],b[2])^mul(a[2],b[0])^mul(a[1],b[1]))===0;
 }
 return {pts,mul,edge};
}
const {edge}=field(4,7), v=range(21);
const masks=v.map(i=>v.reduce((acc,j)=>edge(i,j)?acc|(1<<j):acc,0));
const N=1<<21,cnt=new Uint8Array(N),m=new Uint8Array(N),best=new Uint8Array(22),witness=new Uint32Array(22);
witness[1]=1;
for(let S=1;S<N;S++){
 const bit=S&-S,left=S^bit,i=31-Math.clz32(bit),s=cnt[S]=cnt[left]+1;
 const score=m[S]=m[left]+cnt[left&masks[i]];
 if(score>best[s]){best[s]=score;witness[s]=S;}
 stats.exhaustiveSubsets++;
}
must(reported.every((e,s)=>best[s]===e),"order four realizes all published values");
stats.orbitWitnesses=[...witness];
for(const [q,poly] of [[16,19],[64,67]]){
 const {pts,mul,edge}=field(q,poly), has=x=>mul(mul(x,x),mul(x,x))===x;
 const P=range(pts.length).filter(i=>pts[i].every(has));
 must(P.length===21,"subplane order");
 for(let s=0;s<=21;s++){
   const remain=P.filter((x,j)=>(witness[s]&(1<<j))===0);
   let e=0;for(let i=0;i<remain.length;i++)for(let j=i+1;j<remain.length;j++)if(edge(remain[i],remain[j]))e++;
   const b=remain.filter(i=>pts[i][1]!==0).length;
   must(e-b===34-4*s+reported[s],"nested deletion score");
   stats.nestedTraceRows++;
 }
}
console.log(JSON.stringify(stats));
