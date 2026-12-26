let s=19281762; const rnd=n=>{s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)%n};
const ok=(t,m)=>{if(!t)throw Error(m)}, B=(x,i)=>(x>>>i)&1,A=x=>x<0n?-x:x,R=()=>[BigInt(rnd(35)-17),BigInt(1+rnd(11))];
const clear=l=>{let d=l.reduce((x,[_,y])=>x*y,1n);return l.map(([a,b])=>a*(d/b));};
const sm=(x,a)=>a.reduce((v,w,i)=>v+(B(x,i)?w:0n),0n);
const sat=(x,g,w,t)=>g.reduce((s,[a,b],i)=>s+(sm(x,a)>=b?w[i]:0n),0n)>=t;
const wt=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
let builds=0, trivial=0, pairs=0, slices=0, influences=0;
for(let n=1;n<=8;n++)for(let run=0;run<28;run++){
  let m=1+rnd(5),g=Array.from({length:m},()=>{let a=clear(Array.from({length:n+1},R)),b=a.pop();return [a,b];});
  let w=clear(Array.from({length:m+1},R)),t=w.pop(),oldT=t,oldW=[...w],oldG=g.slice(),W=0n;
  for(let j=0;j<m;j++){if(w[j]<0n){let [a,b]=g[j];g[j]=[a.map(v=>-v),1n-b];w[j]=-w[j];t+=w[j]}W+=w[j];}
  let N=1<<n,target=Array.from({length:N},(_,x)=>sat(x,oldG,oldW,oldT));
  ok(target.every((p,x)=>p===sat(x,g,w,t)),"sign normalize, weak ties");
  if(t<=0n||t>W){ok(target.every(x=>x===(t<=0n)),"range");trivial++;continue;}
  const count=target.filter(Boolean).length;let K=1n;
  for(const [a,b]of g){let bound=a.reduce((s,c)=>s+A(c),A(b));if(bound>=K)K=bound+1n;}K<<=40n;
  const L=W+1n;
  function comp(dir,j){
    const J=BigInt(j),top=g.map(([a,b])=>[dir.map((d,i)=>K*d+(a[i]??0n)),b+K*J]);
    ok(top.every(([a,b])=>A(b-K*J)*(1n<<40n)<=K&&a.every((c,i)=>c>0n&&A(c-K*dir[i])*(1n<<40n)<=K)),"near collinear / thresholds");
    let neg=[dir,J+1n],ant=[dir.map(d=>-d),-J];
    return {m:x=>sat(x,top,w,t),p:x=>sat(x,top.concat([ant]),w.concat([L]),t+L),q:x=>sat(x,top.concat([neg]),w.concat([-L]),t),a:x=>sm(x,dir)<=J};
  }
  let sum=0;
  for(let j=0;j<=n;j++){let U=comp(Array(n).fill(1n),j),y=0,z=0,off=0;
    for(let x=0;x<N;x++){let p=wt(x);ok(U.p(x)===(p===j&&target[x])&&U.q(x)===U.p(x),"slice guard");y+=Number(U.p(x));z+=Number(U.m(x));off+=Number(p>j);}
    ok(z-off===y,"slice offset");sum+=y;slices++;}
  ok(sum===count,"sum all slices");
  let r=Math.ceil(Math.log2(n+1)),s=run%2===0?2:0,Y=1<<r,Z=1<<s,F=N*Y*Z;
  let d=Array(n).fill(1n).concat(Array.from({length:r},(_,i)=>1n<<BigInt(i)),Array(s).fill(BigInt(n+1)));
  let V=comp(d,n),y=0,z=0;
  for(let x=0;x<F;x++){
    const p=Number(sm(x,d)),expected=p===n&&target[x&(N-1)];
    ok(V.p(x)===expected&&V.q(x)===expected&&V.m(x)===(p>n||expected),"padded pointwise");y+=Number(V.p(x));z+=Number(V.m(x));pairs++;
  }
  ok(y===count&&z-((Z-1)*N*Y+N*(Y-1-n)+n*N/2)===count,"parsimonious + baseline");
  for(let i=0;i<n+r+s;i++){
    let h=0;for(let x=0;x<F;x++)h+=Number(V.a(x)!==V.a(x^(1<<i)));
    ok(i<n?h===N:i<n+r?h<=N*Y:h<=2*N*Y,"influence");influences++;
  }
  builds++;
}
console.log({builds,trivial,pairs,slices,influences});