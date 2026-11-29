"use strict";

function replay() {
  let seed=42011;
  function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}

  function graph(n,k,r){
   const labels=Array.from({length:n},()=>random(k)), A=Array.from({length:n},()=>Array(n).fill(null));
   const alpha=Array.from({length:n},(_,v)=>Array.from({length:r},()=>BigInt(random(19)-9)));
   if(n===8)for(let v=0;v<n;v++)for(let t=0;t<r;t++)alpha[v][t]*=10n**35n;
   function build(V){
     if(V.length===1)return {v:V[0]};
     const h=1+random(V.length-1),left=V.slice(0,h),right=V.slice(h);
     const a=build(left),b=build(right);
     const types=Array.from({length:k},()=>Array.from({length:k},()=>random(3)?[random(r),random(r),BigInt(random(19)-9)]:null));
     for(const u of left)for(const v of right){
        const q=types[labels[u]][labels[v]];
        if(q)A[u][v]=A[v][u]=alpha[u][q[0]]+alpha[v][q[1]]+q[2];
     }
     return {a,b,types};
   }
   return {A,root:build(Array.from({length:n},(_,i)=>i)),labels,alpha,r};
  }

  function unique(A,used) {
   let reached=0;
   function rec(mask){
     if(reached>1)return;
     if(!mask){reached++;return;}
     const b=mask&-mask,u=31-Math.clz32(b);
     for(let m=mask^b;m;m&=m-1){
       const c=m&-m,v=31-Math.clz32(c);
       if(A[u][v]!==null)rec(mask^b^c);
     }
   }
   rec(used);return reached===1;
  }
  function countBrute(I){
   const {A}=I,n=A.length;
   let best=0n,ways=0,total=0;
   function visit(free, used,score){
     if(!free){
       if(!unique(A,used))return;
       total++;
       if(score>best){ways=0;best=score;}
       if(score===best)ways++;
       return;
     }
     const b=free&-free,u=31-Math.clz32(b);
     visit(free^b,used,score);
     for(let m=free^b;m;m&=m-1){
       const c=m&-m,v=31-Math.clz32(c);
       if(A[u][v]!==null)visit(free^b^c,used|b|c,score+A[u][v]);
     }
   }
   visit((1<<n)-1,0,0n);return {best,ways,total};
  }
  function annotated(I){
   const {A,root,labels,alpha,r}=I;
   function run(x){
     if(x.v!==undefined){
       const v=x.v;
       return [{open:[],used:0,score:0n,actual:0n},...alpha[v].map((value,t)=>({open:[[v,t]],used:1<<v,score:value,actual:0n}))];
     }
     const left=run(x.a),right=run(x.b),out=[];
     for(const L of left)for(const R of right){
       function match(i,used,open,score,actual){
         if(i===L.open.length){
           const ports=open.concat(R.open.filter((_,j)=>!(used&(1<<j))));
           if(new Set(ports.map(([u])=>labels[u])).size!==ports.length)return;
           out.push({open:ports,used:L.used|R.used,score,actual});return;
         }
         const [u,roleL]=L.open[i];
         match(i+1,used,[...open,L.open[i]],score,actual);
         for(let j=0;j<R.open.length;j++)if(!(used&(1<<j))){
           const [v,roleR]=R.open[j], rule=x.types[labels[u]][labels[v]];
           if(rule && roleL===rule[0] && roleR===rule[1])match(i+1,used|(1<<j),open,score+rule[2],actual+A[u][v]);
         }
       }
       match(0,0,[],L.score+R.score,L.actual+R.actual);
     }
     return out;
   }
   let best=0n,ways=0,total=0;
   for(const q of run(root))if(q.open.length===0&&unique(A,q.used)){
      if(q.score!==q.actual)throw Error("wrong expression charge");
      total++;
      if(q.score>best){ways=0;best=q.score;}
      if(q.score===best)ways++;
   }
   return {best,ways,total};
  }
  let tested=0;
  for(let n=2;n<=8;n++)for(let i=0;i<25;i++){
   const I=graph(n,2+random(2),1+random(3)),a=annotated(I),b=countBrute(I);
   if(a.best!==b.best||a.ways!==b.ways||a.total!==b.total)throw Error("port score or multiplicity");
   tested++;
  }
  return {tested};
}

console.log(replay());
