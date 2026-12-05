function comps(n){
  const out=[];
  for(let a=0;a<=n;a++)for(let b=0;b<=n-a;b++)out.push([a,b,n-a-b]);
  return out;
}
function scan(k){
  const n=3*k+1,B=n+1,F=[1n],M=new Map();
  for(let i=1;i<=n;i++)F[i]=F.at(-1)*BigInt(i);
  const U=comps(k+1),V=comps(k);
  for(const group of [U,V])for(const q of group)q.den=q.reduce((p,v)=>p*F[v],1n);
  let matrices=0;
  for(const a of U)for(const b of V)for(const c of V){
    const v=a[0]+b[0]+c[0],w=a[1]+b[1]+c[1],id=B*v+w,hit=a[0]+b[1]+c[2];
    let l=M.get(id);
    if(!l){l=Array(n+1).fill(0n);M.set(id,l);}
    l[hit]+=F[v]*F[w]*F[n-v-w]/(a.den*b.den*c.den);
    matrices++;
  }
  const R=new Map();
  const mass=F[n]/(F[k+1]*F[k]*F[k]);
  for(const [id,l] of M){
    if(l.reduce((a,b)=>a+b,0n)!==mass)throw Error("row mass");
    R.set(id,Array.from({length:2*k},(_,j)=>{
      const r=j+1;
      return l.reduce((v,x,i)=>v+((i<k+1-r||i>k+r)?x:0n),0n);
    }));
  }
  const sym=m=>m.map((_,i)=>R.get(B*m[i]+m[(i+1)%3]))
       .reduce((a,b)=>a.map((v,i)=>v+b[i]));
  let edges=0,violations=0,oneHueViolations=0,firstOne=null,sorted=0,swapped=0;
  const ans=Array(2*k).fill(0n),single=Array(2*k).fill(0n);
  for(const [id,r] of R){
    const a=id/B|0,b=id%B,c=n-a-b;
    if(b<=c)swapped++;
    if(b+1<c){
      const w=R.get(B*a+b+1);
      for(let i=0;i<r.length;i++)if(r[i]>w[i]){
        oneHueViolations++;
        if(firstOne===null)firstOne=[[a,b,c],[a,b+1,c-1],i+1,r[i].toString(),w[i].toString()];
      }
    }
    for(let i=0;i<r.length;i++)if(r[i]>single[i])single[i]=r[i];
    if(a>b||b>c)continue;
    sorted++;
    const m=[a,b,c],v=sym(m);
    for(let i=0;i<v.length;i++)if(v[i]>ans[i])ans[i]=v[i];
    for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(m[j]-m[i]>=2){
      edges++;const q=m.slice();q[i]++;q[j]--;
      const z=sym(q);
      for(let r=0;r<v.length;r++)if(z[r]<v[r])violations++;
    }
  }
  return {n,matrices,histograms:M.size,sorted,swapped,edges,violations,oneHueViolations,firstOne,mass:mass.toString(),
    aggregate:ans.slice(3).reduce((a,b)=>a+b,0n).toString(),
    separate:(3n*single.slice(3).reduce((a,b)=>a+b,0n)).toString()};
}
const result=[];
for(let k=1;k<=11;k++)result.push(scan(k));
if(result.some(x=>x.violations))throw Error("dominance counterexample in tested progression");
if(result[10].aggregate!=="309774858393816")throw Error("aggregate");
console.log(JSON.stringify(result));
