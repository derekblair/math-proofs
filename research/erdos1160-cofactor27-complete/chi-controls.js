"use strict";
const p=3,mod=x=>(x%p+p)%p,key=a=>a.reduce((v,x)=>p*v+x,0);
const I=[1,0,0,1],Z=[2,0,0,2],det=a=>mod(a[0]*a[3]-a[1]*a[2]);
const mul=(a,b)=>[0,1,2,3].map(i=>mod(a[2*(i>>1)]*b[i&1]+a[2*(i>>1)+1]*b[2+(i&1)]));
const inv=a=>[a[3],-a[1],-a[2],a[0]].map(x=>mod(x*det(a)));
const eq=(a,b)=>key(a)===key(b), conj=(a,b)=>mul(mul(a,b),inv(a));
function span(g){const seen=new Set([key(I)]),a=[I]; for(let i=0;i<a.length;i++)for(const x of g){const b=mul(a[i],x),v=key(b);if(!seen.has(v)){seen.add(v);a.push(b);}}return a;}
let GL=[];for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++){const z=[a,b,c,d]; if(det(z))GL.push(z);}
const SL=GL.filter(x=>det(x)===1),Q=SL.filter(x=>eq(x,I)||eq(x,Z)||eq(mul(x,x),Z));
if(Q.length!==8||span(Q).length!==8)throw Error("Q8");
let checked=0;
for(const K of [SL,GL])for(const a of K.filter(x=>!eq(x,I)&&eq(mul(mul(x,x),x),I))){
 const a2=mul(a,a);
 const N=K.filter(x=>{const c=conj(x,a);return eq(c,a)||eq(c,a2);});
 const F=Q.filter(x=>eq(mul(a,x),mul(x,a)));
 if(N.length!==K.length/4||F.length!==2)throw Error("normalizer or center");
 const n2=N.length/3, choices=new Map,subkey=S=>S.map(key).sort((a,b)=>a-b).join(",");
 for(const x of N)for(const y of N){const S=span([x,y]);if(S.length===n2)choices.set(subkey(S),S);}
 const first=choices.values().next().value;
 if(choices.size!==(n2===2?1:3)||[I,a,a2].some(x=>!choices.has(subkey(first.map(y=>conj(x,y))))))throw Error("odd conjugacy");
 checked++;
}
console.log(JSON.stringify({fixedQ8InBothKinds:2,normalizerSizes:[6,12],orderThreeControls:checked}));
