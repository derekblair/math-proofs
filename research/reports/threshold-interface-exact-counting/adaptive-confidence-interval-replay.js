
let seed=45513837;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
const ok=(q,t)=>{if(!q)throw Error(t)}, bit=(x,j)=>(x>>>j)&1, sgn=x=>x<0n?-1:x>0n?1:0;
function wt(x){let t=0;for(;x;x&=x-1)t++;return t;}
function dot(x,A){return A.reduce((s,v,i)=>s+(bit(x,i)?v:0n),0n);}
function plus(a,b){for(let i=0;i<a.length;i++)a[i]+=b[i];}
const zero=()=>[0n,0n,0n];
function ort(A,B,V,Y,X,g,h){
  let P=Y.map(y=>[dot(y,g.r),dot(y,h.r),[1n,V[y],V[y]**2n]]).sort((p,q)=>sgn(q[0]-p[0]));
  let Q=X.map(x=>[g.t-dot(x,g.l),h.t-dot(x,h.l),x]).sort((p,q)=>sgn(q[0]-p[0])),I=[...new Set(P.map(p=>p[1]))].sort((a,b)=>sgn(a-b)),F=Array.from({length:I.length+1},zero),ret=new Map();
  function lb(v){let l=0,r=I.length;while(l<r){let j=(l+r)>>1;if(I[j]<v)l=j+1;else r=j;}return l;}
  let j=0,total=zero();
  for(let [a,b,x]of Q){
    while(j<P.length&&P[j][0]>=a){let [_,y,w]=P[j++];plus(total,w);for(let k=lb(y)+1;k<F.length;k+=k&-k)plus(F[k],w);}
    let p=total.slice();for(let k=lb(b);k>0;k-=k&-k)for(let z=0;z<3;z++)p[z]-=F[k][z];ret.set(x,p);
  }
  return ret;
}
const value=(x,y,G)=>G.reduce((s,g)=>s+(dot(x,g.l)+dot(y,g.r)>=g.t?g.w:0n),0n);
function run(A,B,t,V,G){
  const X=Array.from({length:1<<A},(_,i)=>i), Y=Array.from({length:1<<B},(_,i)=>i),
    taut={l:Array(A).fill(0n),r:Array(B).fill(0n),t:0n,w:1n};
  let momentTests=0,checks=0,candidates=0,groups=0;
  function moments(Y,X){
    const out=new Map(X.map(x=>[x,[zero(),zero(),zero()]]));
    for(let r=0;r<=B;r++){
      let y=Y.filter(v=>wt(v)===r),x=X.filter(v=>wt(v)===t-r);if(!y.length||!x.length)continue;groups++;
      let D=ort(A,B,V,y,x,taut,taut);for(const v of x)out.get(v)[0]=D.get(v);
      for(const g of G){D=ort(A,B,V,y,x,g,taut);for(const v of x)plus(out.get(v)[1],D.get(v).map(z=>z*g.w));
        for(const h of G){D=ort(A,B,V,y,x,g,h);for(const v of x)plus(out.get(v)[2],D.get(v).map(z=>z*g.w*h.w));}}
    }
    for(let x of X){let D=out.get(x),E=[zero(),zero(),zero()];
      for(let y of Y)if(wt(x)+wt(y)===t){let r=value(x,y,G),v=V[y];for(let i=0;i<=2;i++)for(let j=0;j<=2;j++)E[i][j]+=r**BigInt(i)*v**BigInt(j);}
      for(let i=0;i<=2;i++)for(let j=0;j<=2;j++)ok(D[i][j]===E[i][j],"batched mixed moments");momentTests++;}
    return out;
  }
  function fit(M){
    const [C,[x,y],[A,B,D]]=M;if(A===0n)return {zero:true,aa:0n,bb:0n,d:1n};
    let det=A*D-B*B;ok(det>=0n,"PSD");
    if(det===0n)return {aa:x,bb:0n,d:A};
    return {aa:x*D-y*B,bb:y*A-x*B,d:det};
  }
  const P=moments(Y,X),F=new Map(X.map(x=>[x,fit(P.get(x))]));
  function energy(c,M){let {aa:a,bb:b,d}=c;if(c.zero)return 0n;return d*d*M[0][0]-2n*d*(a*M[1][0]+b*M[1][1])+a*a*M[2][0]+2n*a*b*M[2][1]+b*b*M[2][2];}
  const baseline=(x,y)=>{const f=F.get(x);return f.zero||f.aa+f.bb*V[y]>=0n;};
  let total=0,raw=0,en=0;
  for(let x of X){
    let paid=energy(F.get(x),P.get(x)),N=P.get(x)[0][0],den=F.get(x).d**2n;
    ok(paid>=0n&&paid<=den*N,"learned normalized residual no worse than zero");en+=Number(paid)/Number(den);
    let p=Y.filter(y=>wt(x)+wt(y)===t),ord=p.slice().sort((y,z)=>sgn(V[y]-V[z])),b=F.get(x).bb;
    let l=0,r=ord.length;while(l<r){let j=(l+r)>>1,pass=baseline(x,ord[j]);if((b>=0n&&!pass)||(b<0n&&pass))l=j+1;else r=j;}
    let base=b>=0n?ord.length-l:l;ok(base===p.filter(y=>baseline(x,y)).length,"baseline binary threshold");total+=base;
    raw+=p.filter(y=>value(x,y,G)>=0n).length;
  }
  let cur=new Map([[0,X]]);
  for(let l=0;l<=B;l++){
    let next=new Map();
    for(const [prefix,Xs]of cur){let ys=Y.filter(y=>(y&((1<<l)-1))===prefix),M=l===0?P:moments(ys,Xs),good=[];
      for(let x of Xs){let c=F.get(x);if(energy(c,M.get(x))<c.d*c.d)continue;good.push(x);candidates++;
        if(l===B){const f=value(x,prefix,G)>=0n,h=baseline(x,prefix);total+=Number(f)-Number(h);checks++;}
      }
      if(l<B&&good.length){next.set(prefix,good);next.set(prefix+(1<<l),good);}
    }
    cur=next;
  }
  ok(total===raw,"exact label correction");

  let got=0,touched=0,closed=0,maxdepth=0;
  for(let k=0;k<=B;k++){
    let order=Y.filter(y=>wt(y)===k).sort((a,b)=>sgn(V[a]-V[b])||a-b);
    let rows=X.filter(x=>wt(x)===t-k);
    function walk(L,H,Xs,dep){
      if(!Xs.length||L===H)return;
      maxdepth=Math.max(maxdepth,dep);
      const yy=order.slice(L,H), MM=moments(yy,Xs);let open=[];
      for(let x of Xs){
        touched++;
        let M=MM.get(x),f=fit(M),q=energy(f,M);
        if(q>=f.d*f.d){ok(H-L>1,"singleton fit exact");open.push(x);continue;}
        const p=y=>f.zero||f.aa+f.bb*V[y]>=0n;
        let a=L,b=H;
        while(a<b){let i=(a+b)>>1,v=p(order[i]);if((f.bb>=0n&&!v)||(f.bb<0n&&v))a=i+1;else b=i;}
        let c=f.bb>=0n?H-a:a-L;
        ok(c===yy.filter(y=>value(x,y,G)>=0n).length,"certified interval true label");
        got+=c;closed++;
      }
      if(open.length){let m=(L+H)>>1;walk(L,m,open,dep+1);walk(m,H,open,dep+1);}
    }
    walk(0,order.length,rows,0);
  }
  ok(got===raw,"adaptive interval label learner");
  return {momentTests,checks,candidates,groups,en,touched,closed,maxdepth};
}
const totals={cases:0,momentTests:0,checks:0,candidates:0,groups:0,touched:0,closed:0,maxdepth:0,maxSepEnergy:0};
for(let a=2;a<=5;a++)for(let j=0;j<10;j++){
  let b=a,t=j%3?a:1+rnd(a+b-1),V=Array.from({length:1<<b},()=>BigInt(rnd(31)-15)),
    G=Array.from({length:4},()=>({l:Array.from({length:a},()=>BigInt(rnd(31)-15)),r:Array.from({length:b},()=>BigInt(rnd(31)-15)),w:BigInt(rnd(13)-6),t:BigInt(rnd(31)-15)}));
  const A=run(a,b,t,V,G);for(let z of ["momentTests","checks","candidates","groups","touched","closed","maxdepth"])totals[z]+=A[z];totals.cases++;
}
for(let a=2;a<=5;a++){
  let V=Array.from({length:1<<a},(_,i)=>BigInt(i)),Z=Array.from({length:a},(_,j)=>3n**BigInt(j)),C=Z.reduce((s,x)=>s+x),d=(1n<<BigInt(5*a)),R0=[{l:Array(a).fill(0n),t:0n,w:-1n},{l:Array.from({length:a},(_,i)=>i===0?1n:0n),t:1n,w:2n}],
    G=[];for(let g of R0){let q=Z.map((z,i)=>z*100n+g.l[i]);G.push({...g,r:Array(a).fill(0n),w:g.w*d});G.push({l:q,r:Z.map(z=>z*100n),t:C*100n+g.t,w:-2n*g.w*d});G.push({l:Z,r:Z,t:C+1n,w:2n*g.w*d});}
  for(let i=0;i<a;i++){G.push({l:Array(a).fill(0n),r:Array.from({length:a},(_,j)=>i===j?1n:0n),t:1n,w:1n<<BigInt(i)});}
  for(let x=0;x<1<<a;x++){let s=new Set();for(let y=0;y<1<<a;y++)if(wt(x)+wt(y)===a){let r=(bit(x,0)?1n:-1n)*d*(y===(((1<<a)-1)^x)?-1n:1n)+BigInt(y);
    ok(r===value(x,y,G),"depth two spectrum separator");s.add(r);}
    let n=0;for(let y=0;y<1<<a;y++)n+=Number(wt(x)+wt(y)===a);
    ok(s.size===n,"all row raw scores distinct");}
  let A=run(a,a,a,V,G);ok(A.en<=4.1*(1<<a),"small calibration");totals.maxSepEnergy=Math.max(totals.maxSepEnergy,A.en);
  for(let z of ["momentTests","checks","candidates","groups","touched","closed","maxdepth"])totals[z]+=A[z];totals.cases++;
}
console.log(totals);