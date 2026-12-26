'use strict';
console.log(JSON.stringify((() => {
let state=0x7acbf;const rn=n=>((state=(Math.imul(state,1664525)+1013904223)>>>0)>>>9)%n;
const pop=v=>{let t=0;while(v){v&=v-1;t++}return t};let trials=0, polys=0,exchanges=0;
for(let n=1;n<=4;n++)for(let tr=0;tr<18;tr++){
 const N=1<<n,w=Array.from({length:n},()=>rn(7)),th=rn(w.reduce((a,b)=>a+b,0)+2);
 let D=Array.from({length:N},(_,x)=>x).filter(x=>w.reduce((s,v,j)=>s+v*(x>>j&1),0)<th);
 if(tr%2){let generators=Array.from({length:7},()=>rn(N));D=Array.from({length:N},(_,x)=>x).filter(x=>generators.some(g=>(x&g)===x));}
 for(let d=0;d<=n;d++){
  let mons=Array.from({length:N},(_,x)=>x).filter(x=>pop(x)<=d),min=Infinity,want=Infinity;
  for(let s of mons)want=Math.min(want,D.filter(x=>(x&s)===s).length);
  for(let c=1;c<(1<<mons.length);c++){
   let cnt=0;for(let x of D){let y=0;for(let j=0;j<mons.length;j++)if((c>>j&1)&&((mons[j]&x)===mons[j]))y^=1;cnt+=y;}
   min=Math.min(min,cnt);polys++;
  }
  if(want!==min)throw Error("downset footprint");
  if(tr%2===0){let a=w.map((v,j)=>[v,j]).sort((a,b)=>b[0]-a[0]),S=a.slice(0,d).reduce((y,[v,j])=>y|(1<<j),0);
    if(D.filter(x=>(x&S)===S).length!==want)throw Error("largest weights");exchanges++;}
  trials++;
 }
}
return {trials,polys,exchanges};
})()));
