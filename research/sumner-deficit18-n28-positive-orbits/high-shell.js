function seat(A){
 function subtree(u,p){
  const V=[u];for(const [w] of A[u])if(w!==p)V.push(...subtree(w,u));
  return V;
 }
 const cap=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31];
 function capacity(v,p){
  const V=subtree(v,p),X=new Set(V),b=V.length;
  if(b<=2)return [b,b];
  const E=V.map(u=>A[u].filter(([w])=>X.has(w)));
  const L=E.filter(e=>e.length===1).length;
  if(L===2)return [b,b+Number([3,5,7].includes(b)&&E.every(e=>e.length!==2||e[0][1]===e[1][1]))];
  let c=Math.min(cap[b],Math.floor(1.5*(b+L)-2),L===3&&b>=5?b+1:Infinity); if(b===13&&L<=4)c=Math.min(c,22); if(b===12&&L<=5)c=Math.min(c,20); if(b===11&&L<=6)c=Math.min(c,19);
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

const nreal=17, rooted=[[],[[]]];
for(let n=2;n<=10;n++){
 const pool=rooted.flatMap((z,b)=>z.map(t=>[b,t]));const P=[];
 function f(r,j,z){if(!r){P.push(z);return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;f(r-b,i,z.concat([w]));}
 }
 f(n-1,0,[]);rooted[n]=P;
}
function skels(n){
 const R=new Map();
 for(const t of rooted[n]){
  const A=[];function walk(t,p){const v=A.length;A.push([]);if(p>=0){A[p].push(v);A[v].push(p);}for(const s of t)walk(s,v);}
  walk(t,-1);
  function key(u,p){return "("+A[u].filter(w=>w!==p).map(w=>key(w,u)).sort().join("")+")";}
  const code=A.map((_,u)=>key(u,-1)).sort()[0];
  R.set(code,A);
 }
 return [...R.values()];
}
const catalog=Array.from({length:11},(_,n)=>n>=2?skels(n):[]);if(String(catalog.slice(2).map(x=>x.length))!=='1,1,2,3,6,11,23,47,106')throw Error('unsigned core census');
function gamma(A,r){
 const B=A.map(()=>[]),indeg=A.map(()=>0);
 function go(u,p){for(const [v,s] of A[u])if(v!==p){if(s===-1){B[u].push(v);B[v].push(u);indeg[u]++;}go(v,u);}}
 go(r,-1);
 let ans=0;const seen=new Set();
 for(let j=0;j<B.length;j++)if(B[j].length&&!seen.has(j)){
  const stack=[j];let n=0,l=0;
  while(stack.length){const u=stack.pop();if(seen.has(u))continue;seen.add(u);n++;if(!indeg[u])l++;stack.push(...B[u]);}
  ans+=n+l-2;
 }
 return ans;
}
function key(A){function go(v,p){return "("+A[v].filter(([w])=>w!==p).map(([w,s])=>(s===1?"+":"-")+go(w,v)).sort().join("")+")";}
 return A.map((_,v)=>go(v,-1)).sort()[0];}
const jobs=[];for(let m=36;m<=39;m++)for(let l=2;l<17;l++)if(Math.min(41,Math.floor(1.5*(17+l)-2),Math.max(32,64-2*l))>m)jobs.push([m,l]);const verbose=process.env.LITS==="1";
const want=[2,7,0,0,0,4,12,0,0,7,18,82,12]; let idx=0;
for(const [M,L] of jobs){
 const missing=[],passed=new Set(),all=new Set();let pseudo=0, cores=0;
 for(let O=L-(M-35);O<=L;O++){
  const n=17-O,I=L-O;
  for(const A0 of catalog[n]){
   const E=A0.flatMap((W,u)=>W.filter(v=>u<v).map(v=>[u,v]));
   for(let word=0;word<1<<E.length;word++){
    const A=Array.from({length:n},()=>[]);
    for(const [i,[u,v]] of E.entries()){const d=(word>>i&1)?1:-1;A[u].push([v,d]);A[v].push([u,-d]);}
    const G=Math.min(...A.map((e,v)=>e.every(([w,s])=>s===1)?gamma(A,v):Infinity));
    if(16+L+G<=M)continue;
    cores++;
    const N=[];
    function gen(j,R,inleft){
     if(j===n){
      if(R||inleft)return;
      pseudo++;
      const B=A.map(e=>e.slice());
      for(let x=0;x<n;x++)for(let t=0;t<N[x];t++){const y=B.length;B[x].push([y,1]);B.push([[x,-1]]);}
      const k=key(B);if(all.has(k))return;all.add(k);
      if(seat(B)<=M)passed.add(k);else missing.push({A:B,key:k});
      return;
     }
     const internal=A[j].length>1,min=internal?0:(A[j][0][1]===1?0:1);
     for(let t=min;t<=R;t++){
      const reduced=inleft-Number(t===0&&!internal);
      if(reduced<0)continue;
      N[j]=t;gen(j+1,R-t,reduced);
     }
    }
    gen(0,O,I);
   }
  }
 }
 if(missing.length||all.size!==want[idx++])throw Error('high score exact roster');
 console.log(JSON.stringify({M,L,cores,pseudo,unique:all.size,passed:passed.size,missing:missing.length,S:verbose?missing:missing.slice(0,1)}));
}
if(idx!==want.length)throw Error("roster length");
console.log("D18-N28-B17-HIGH-SCORE-DH-CORE-CONTROL-PASS");
