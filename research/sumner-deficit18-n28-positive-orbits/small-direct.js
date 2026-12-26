function seat(A){
 function subtree(u,p){
  const V=[u];for(const [w] of A[u])if(w!==p)V.push(...subtree(w,u));
  return V;
 }
 const cap=[0,1,2,4,6,8,10,12,14,16,18];
 function capacity(v,p){
  const V=subtree(v,p),X=new Set(V),b=V.length;
  if(b<=2)return [b,b];
  const E=V.map(u=>A[u].filter(([w])=>X.has(w)));
  const L=E.filter(e=>e.length===1).length;
  if(L===2)return [b,b+Number([3,5,7].includes(b)&&E.every(e=>e.length!==2||e[0][1]===e[1][1]))];
  const c=Math.min(cap[b],Math.floor(1.5*(b+L)-2),L===3&&b>=5?b+1:Infinity);
  return [b,c];
 }
 let best=Infinity;
 function go(P,v){
  const F=[...P,v],L=[],R=[];
  for(const [i,u] of F.entries())for(const [w,s] of A[u])if(!F.includes(w)){
   const [b,c]=capacity(w,u);
   (s===-1?L:R).push([b,2*(c-b)+(s===-1?i:F.length-1-i)]);
  }
  function lane(X){
   let used=0,out=0;
   for(const [b,o] of X.sort((a,b)=>b[1]-a[1])){used+=b;out=Math.max(out,2*used+o-1);}
   return out;
  }
  best=Math.min(best,F.length+lane(L)+lane(R));
  for(const [w,s] of A[v])if(s===1)go(F,w);
 }
 for(let v=0;v<A.length;v++)go([],v);
 return best;
}
const GOAL=Number(process.env.N||8);const want=[0,1,1,2,5,15,49,180,701,2891,12371];
const T=[[],["()"]];
for(let n=2;n<=GOAL;n++){
 const pool=T.flatMap((r,b)=>r.flatMap(t=>["+"+t,"-"+t].map(s=>[b,s])));
 const P=[];
 function f(r,j,z){if(!r){P.push("("+z.slice().sort().join("")+")");return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;f(r-b,i,z.concat(w));}
 }
 f(n-1,0,[]);if(new Set(P).size!==P.length)throw Error("dup");
 T[n]=P;
}

const seen=new Set();let max=0;const hist={};
for(const t of T[GOAL]){
 const A=[];let i=0;
 function go(p,d){if(t[i++]!=="(")throw Error("root bracket");const u=A.length;A.push([]);if(p>=0){A[p].push([u,d]);A[u].push([p,-d]);}
  while(t[i]==="+"||t[i]==="-"){const s=t[i++]==="+"?1:-1;go(u,s);}
  if(t[i++]!==")")throw Error("end");}
 go(-1,0);
 function w(v,p,d){return "("+A[v].filter(([z])=>z!==p).map(([z,s])=>(s*d===1?"+":"-")+w(z,v,d)).sort().join("")+")";}
 const k=A.flatMap((_,v)=>[w(v,-1,1),w(v,-1,-1)]).sort()[0];
 if(seen.has(k))continue;seen.add(k);
 const bound=seat(A);max=Math.max(max,bound);hist[bound]=(hist[bound]||0)+1;
}
if(seen.size!==want[GOAL])throw Error("global roster");

console.log(JSON.stringify({n:GOAL,census:seen.size,hist,max}));
