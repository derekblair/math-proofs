function bank(max,rep,k){
 const EType=[[0,1],[2,3],[0,2],[1,3],[0,3],[1,2]],T=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
 let out=new Map(),rows=[];
 for(let n=5;n<=max;n++){
  const V=Array.from({length:n},(_,i)=>i),red=[0,...V.slice(2),1],edge=(a,b)=>n*Math.min(a,b)+Math.max(a,b),es=P=>P.slice(1).map((y,i)=>edge(P[i],y)),R=es(red),rs=new Set(R),rm=new Map(R.map((e,i)=>[e,1<<i])),all=(1<<n)-1;
  let count=0,unique=0;
  for(let free=2;free<n;free++){
   const pt=rep.map(x=>x===2?free:x),a=pt[2],b=pt[3];let q=[a];
   function gen(u,left){if(left){
     for(let l=left;l;l&=l-1){let j=31-Math.clz32(l&-l);if(rs.has(edge(u,j)))continue;q.push(j);gen(j,left^(1<<j));q.pop();}return;}
     if(rs.has(edge(u,b)))return;count++;
     const Q=[...q,b],EE=[...R,...es(Q)],Z=V.map(()=>0);for(const e of EE){const x=e/n|0,y=e%n;Z[x]|=1<<y;Z[y]|=1<<x;}
     function paths(i,j,mask,fn){
      if(i===j){if(mask===0)fn(0);return;}
      function g(u,rem,m){if(!rem){if(Z[u]>>j&1)fn(m|(rm.get(edge(u,j))||0));return;}for(let l=rem&Z[u];l;l&=l-1){let x=31-Math.clz32(l&-l);g(x,rem^(1<<x),m|(rm.get(edge(u,x))||0));}}
      g(i,mask,0);
     }
     const pp=EType.map(([i,j])=>{let a=pt[i],b=pt[j],z=[];paths(a,b,all&~((1<<a)|(1<<b)),x=>z.push(x));return z;});
     const marks=[];for(let i=0;i<R.length;i++){
      if(k===1)marks.push([1<<i,[R[i]]]);else for(let j=i+2;j<R.length;j++)marks.push([(1<<i)|(1<<j),[R[i],R[j]]]);
     }
     let valid=marks.filter(([m])=>pp[0].filter(x=>(x&m)===m).length===1);if(!valid.length)return;
     const cv=T.map(([[i,j],[k,l]])=>{
       const a=pt[i],b=pt[j],c=pt[k],d=pt[l],A=(1<<a)|(1<<b),B=(1<<c)|(1<<d),z=new Set();if(A&B)return z;
       const I=all&~(A|B);for(let s=I;;s=(s-1)&I){paths(a,b,s,x=>paths(c,d,I^s,y=>z.add(x|y)));if(!s)break;}return z;
     });
     for(const [m,mark] of valid){
      let p=pp.reduce((s,L,i)=>s|(+L.some(x=>(x&m)===m)<<i),0),c=cv.reduce((s,L,i)=>s|(+[...L].some(x=>(x&m)===m)<<i),0);
      unique++;if(!out.has(p+64*c))out.set(p+64*c,{n,pt,red,Q,marks:mark.map(x=>[x/n|0,x%n]),p,c});
     }
   }
   gen(a,all&~((1<<a)|(1<<b)));
  }
  rows.push({n,count,unique,ns:out.size});
 }
 return {rows,sigs:[...out.values()]};
}
const [X,Y,W]=[bank(10,[0,1,0,2],2),bank(10,[0,1,2,0],1),bank(10,[0,1,1,2],1)];
for(const C of [Y,W])for(const x of X.sigs)for(const y of C.sigs){
 if((x.p&y.p)===1&&!Array.from({length:3},(_,i)=>i).some(i=>(x.c>>i&1)&&(y.c&~(1<<i))))throw Error('incompatible arms');
}
console.log(JSON.stringify([X,Y,W],null,2));

