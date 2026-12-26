
const ok=(v,t)=>{if(!v)throw Error(t);};
const bt=(x,i)=>(x>>>i)&1;
function wt(x){let n=0;for(;x;x&=x-1)n++;return n;}
const rot=x=>((x<<1)|(x>>>3))&15;
const rotBlock=(x,j)=>x^((rot((x>>>(4*j))&15)^((x>>>(4*j))&15))<<(4*j));
const sw=(x,i,j)=>bt(x,i)===bt(x,j)?x:x^(1<<i)^(1<<j);
function DS(n){let p=Array.from({length:n},(_,i)=>i),f=i=>i===p[i]?i:p[i]=f(p[i]);return {f,u:(i,j)=>p[f(i)]=f(j)};}
const O=[],orbit=[];
for(let x=0;x<16;x++)if(orbit[x]===undefined){let S=[x];for(let y=rot(x);y!==x;y=rot(y))S.push(y);
  for(let v of S)orbit[v]=O.length;O.push(S);}
ok(O.length===6&&O.map(x=>wt(x[0])).sort().join()==="0,1,2,2,3,4","orbit polynomial");
let seed=38291;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
let cases=0,profileChecks=0,exactGenerators=0,checkedVertices=0,leafOverlap=0,partialForests=0;
for(let m=1;m<=3;m++){
  const n=4*m,V=Array.from({length:1<<n},(_,x)=>x).filter(x=>wt(x)===2*m);
  const d=(x,i)=>(x>>>(4*i))&15;
  const grade=x=>Array.from({length:m},(_,i)=>d(x,i)).reduce((s,u,i)=>s+8**i*(wt(u)+5*Number(u===5||u===10)),0);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let count=V.filter(x=>grade(x)!==grade(sw(x,i,j))).length;
    ok((count===0)===(i>>2==j>>2&&j-i===2),"exact transposition separation");
    if(count>0)ok(count>=V.length/9,"nonexact dense margin");
    exactGenerators++;
  }
  const P=new Map();
  for(let x of V){const k=Array.from({length:m},(_,i)=>orbit[d(x,i)]).join();if(!P.has(k))P.set(k,[]);P.get(k).push(x);}
  ok(P.size<=6**m,"profile benchmark");
  for(let it=0;it<15;it++){
    const val=new Map(V.map(x=>[x,grade(x)]));for(let k=0;k<it%5;k++){let x=V[rnd(V.length)];val.set(x,val.get(x)+500+rnd(800));}
    const T=val.get(V[rnd(V.length)]),exact=V.filter(x=>val.get(x)>=T).length;let ans=0;
    for(const arr of P.values()){
      let indexes=new Map(arr.map((x,i)=>[x,i])),M=new Set();
      for(let x of arr)for(let j=0;j<m;j++){let y=rotBlock(x,j);
        if(val.get(x)!==val.get(y)){M.add(x);M.add(y);}}
      if(!M.size){ans+=val.get(arr[0])>=T?arr.length:0;profileChecks++;continue;}
      let A=[];
      function rec(k,P,pts,bad){
        if(!bad.length||k===m){A.push({P,pts});return;}
        for(let u of O[orbit[d(pts[0],k)]]){
          rec(k+1,P.concat(u),pts.filter(x=>d(x,k)===u),bad.filter(x=>d(x,k)===u));}
      }
      rec(0,[],arr,[...M]);let ind=new Map();for(let [i,z]of A.entries())for(let x of z.pts)ind.set(x,i);
      let C=DS(arr.length),D=DS(A.length);
      for(let x of arr)for(let j=0;j<m;j++){let y=rotBlock(x,j);if(val.get(x)===val.get(y))C.u(indexes.get(x),indexes.get(y));}
      for(let [i,a]of A.entries())for(let j=0;j<m;j++){
        let p=a.P.map((u,k)=>k===j?rot(u):u);
        for(let [k,b]of A.entries()){
          if(!p.slice(0,b.P.length).every((u,h)=>u===b.P[h]))continue;
          leafOverlap++;
          if(a.P.length===m&&b.P.length===m&&val.get(a.pts[0])!==val.get(b.pts[0]))continue;
          D.u(i,k);
        }
      }
      for(let x of arr)for(let y of arr)ok((C.f(indexes.get(x))===C.f(indexes.get(y)))===(D.f(ind.get(x))===D.f(ind.get(y))),"cyclic repaired connected components");
      for(let a of A)if(val.get(a.pts[0])>=T)ans+=a.pts.length;
      checkedVertices+=arr.length;partialForests++;profileChecks++;
    }
    ok(ans===exact,"exact accepted output");cases++;
  }
}
console.log({cases,profileChecks,exactGenerators,checkedVertices,leafOverlap,partialForests});
