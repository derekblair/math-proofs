import assert from 'node:assert/strict';
const K=32,N=256,id=(j,u,v)=>32*(j&7)+8*(u&3)+(v&7);
const parts=x=>[x>>5,(x>>3)&3,x&7];
const add=(x,y)=>{const [j,u,v]=parts(x),[k,w,z]=parts(y);return id(j+k,u+w,v^z)};
const neg=x=>{const [j,u,v]=parts(x);return id(-j,-u,v)};
const S=new Set();
for(const [j,u,n] of [[1,1,3],[2,1,8],[3,0,8],[3,1,8],[4,0,8]])for(let v=0;v<n;v++){
 const x=id(j,u,v);S.add(x);S.add(neg(x));
}
assert(!S.has(0));for(const x of S)for(const y of S)assert(!S.has(add(x,y)));
const plus=new Set([...S].filter(x=>(x>>5)===3).flatMap(x=>[...S].filter(y=>(y>>5)===3).map(y=>add(x,y))));
const H=Array.from({length:K},(_,k)=>k).filter(k=>[...plus].every(x=>plus.has(add(x,k))));
assert.equal(plus.size,24);assert.equal(K/H.length,4);
const masks=Array.from({length:256},(_,m)=>m).filter(m=>m.toString(2).replaceAll('0','').length===4);
const edges=(m,proj)=>{
 const xs=Array.from({length:N},(_,x)=>x).filter(x=>(m>>proj(x))&1);
 assert.equal(xs.length,N/2);
 return xs.reduce((t,x)=>t+[...S].filter(y=>(m>>proj(add(x,y)))&1).length,0)/2;
};
const old=Math.min(...masks.map(m=>edges(m,x=>x>>5)));
const newer=edges(15,x=>{const[j,u]=parts(x);return(j+2*u)&7});
assert.equal(old,1312);assert.equal(newer,608);
assert(50*old>N*N&&50*newer<N*N);
let residual=0,residualWithoutTrigger=0;
const n=32;
function sgn(a,b){if(!a)return Math.sign(b);if(!b||Math.sign(a)===Math.sign(b))return Math.sign(a);return Math.sign(a)*Math.sign(a*a-2*b*b)}
for(let b=0;b<=n;b++)for(let c=0;c<=n;c++)for(let d=b;d<=n;d++)for(let e=0;e<=n;e++){
 const x=[0,b,c,d,e,d,c,b];
 if(x.some((v,j)=>v&&x.some((w,k)=>w+x[(j+k)&7]>n)))continue;
 if(sgn(25*2*(b+c+d)-28*n,25*(b-d))>0)continue;
 const A=6*b+4*c+2*d,B=8*c+4*e;
 if(25*Math.min(A,B)<=64*n)continue;
 residual++;
 assert(8*c>n && 16*(2*d+c)>17*n && 8*d>3*n);
 if(!(4*c>n&&8*(2*d+c)>9*n))residualWithoutTrigger++;
}
console.log(JSON.stringify({residual,residualWithoutTrigger,fixtureOld:old,fixtureNew:newer,index:K/H.length}));
