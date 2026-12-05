
const ok=(v,m)=>{if(!v)throw Error(m);};
function wt(x){let t=0;while(x){x&=x-1;t++;}return t;}
const bit=(x,j)=>(x>>>j)&1;
function path(D,x,y,L){
  const R=D.filter(k=>bit(x^y,k)),d=R.length,m=D.length;
  ok(d>0&&L>=d&&L<1<<m&&((L-d)&1)===0,"admissible path");
  if(L===d){let v=x,A=[v];for(const j of R){v^=1<<j;A.push(v);}return A;}
  const c=R[0],W=D.filter(k=>k!==c);
  const j=d===1?W[0]:d===2?W.find(k=>k!==R[1]):R[1],z=x^(1<<j),zz=z^(1<<c);
  const d0=1,d1=wt(zz^y),M=1<<(m-1),max0=M-1,max1=M-(d1&1?1:2);
  const L0=Math.max(d0,L-1-max1),L1=L-1-L0;
  ok(L0<=max0&&L1>=d1,"interval of lengths");
  return path(W,x,z,L0).concat(path(W,zz,y,L1));
}
function data(n){
  let r=Math.ceil(Math.log2(n+1)),w=r-1;if((w&1)!==(n&1))w--;
  const D=Array.from({length:r},(_,j)=>j),A=1,C=((1<<(w+1))-1)^1;
  let S=path(D,A,A^C,n),extra=r-w-1;
  ok(S.length===n+1&&new Set(S).size===S.length&&S.slice(1).every((s,i)=>wt(s^S[i])===1),"path returns simple gray");
  let tags=[S.map(s=>s|((extra?1:0)<<(r+1))),S.map(s=>(s^3)|(1<<r)|((extra?1:0)<<(r+1)))];
  ok(new Set(tags.flat()).size===2*(n+1),"disjoint tags");
  let N=n+r+1+extra,T=N/2;
  for(const t of tags)ok(n+wt(t[0])+wt(t[n])===N,"endpoints");
  ok((wt(tags[0][0])^wt(tags[1][0]))&1,"opposing parities");
  return {N,T,tags,tagBits:N-n};
}
let paths=0, encodes=0, reverseChecks=0;
for(let n=4;n<=1024;n++){data(n);paths++;}
for(let n=4;n<=15;n++){
  const {N,T,tags}=data(n),codes=new Set();
  for(let x=0;x<(1<<n);x++){
    let valid=[];
    for(let k=0;k<2;k++){let arr=tags[k],i=arr.findIndex((t,i)=>wt(x^((1<<i)-1))+wt(t)===T);
      if(i>=0)valid.push([k,i]);}
    ok(valid.length===1,"one valid track");
    const [k,i]=valid[0],u=x^((1<<i)-1),tag=tags[k][i],code=u|(tag<<n);
    ok(wt(code)===T&&!codes.has(code),"injective central");
    codes.add(code);encodes++;
    for(let j=0;j<i;j++){
      let a=wt(x^((1<<j)-1))+wt(tags[k][j])-T,
          b=i-j-2*wt((u>>>j)&((1<<(i-j))-1))+wt(tags[k][j])-wt(tag);
      ok(a!==0&&a===b,"canonical linear identity");reverseChecks++;
    }
  }
}
let seed=617513;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
const lin=(x,a)=>a.reduce((s,c,j)=>s+(bit(x,j)?c:0),0);
function compile(n,m){
  const {N,T,tags,tagBits}=data(n),W=Array.from({length:m},()=>1+rnd(8)),H=W.reduce((s,w)=>s+w,0),cut=1+rnd(H),L=H+1;
  let G=Array.from({length:m},(_,j)=>({a:Array.from({length:n},()=>rnd(31)-15),b:rnd(31)-15,w:W[j]}));
  const score=(x,A)=>A.reduce((s,g)=>s+(lin(x,g.a)>=g.b?g.w:0),0),Z=[];
  function gate(a,b,w,tag){ if(!w)return;
    const K=1+a.reduce((s,x)=>s+Math.abs(x),Math.abs(b));
    let q=Array.from({length:tagBits},(_,j)=>-K*(1-2*bit(tag,j)));
    Z.push({a:a.concat(q),b:b+K*wt(tag),w});
  }
  for(const arr of tags)for(let i=0;i<=n;i++){
    let tag=arr[i];
    for(const g of G)gate(g.a.map((v,j)=>j<i?-v:v),g.b-g.a.slice(0,i).reduce((s,v)=>s+v,0),g.w,tag);
    for(let j=0;j<i;j++){
      let c=i-j+wt(arr[j])-wt(tag), a=Array.from({length:n},(_,k)=>j<=k&&k<i?-2:0);
      gate(a,1-c,L,tag);gate(a.map(u=>-u),1+c,L,tag);
    }
    gate(Array(n).fill(0),0,(n-i)*L,tag);
  }
  const newCut=n*L+cut,PL=Z.reduce((s,g)=>s+g.w,0)+1;
  let shift=1+Z.reduce((M,g)=>Math.max(M,g.a.reduce((s,c)=>s+Math.abs(c),Math.abs(g.b))),0);
  let V=Z.map(g=>({a:g.a.map(c=>c+shift),b:g.b+shift*T,w:g.w}));
  let R=V.concat([{a:Array(N).fill(-1),b:-T,w:PL}]);
  let baseline=0,expected=0,mid=0,allm=0,total=0,pointchecks=0;
  for(let x=0;x<1<<n;x++)expected+=Number(score(x,G)>=cut);
  for(let out=0;out<1<<N;out++){
    let weight=wt(out),a=score(out,Z)>=newCut,b=score(out,V)>=newCut,c=score(out,R)>=newCut+PL;
    ok(b===(weight>T||(weight===T&&a)),"monotone threshold shift");
    ok(c===(weight===T&&a),"one guard");
    baseline+=Number(weight>T);mid+=Number(weight===T&&a);allm+=Number(b);total+=Number(c);pointchecks++;
  }
  ok(expected===mid&&mid===total&&mid===allm-baseline,"parsimonious circuit");
  return pointchecks;
}
let pointchecks=0, builds=0;
for(let n=4;n<=7;n++)for(let j=0;j<8;j++){pointchecks+=compile(n,1+rnd(4));builds++;}
console.log({paths,encodes,reverseChecks,builds,pointchecks});

let centeredBuilds=0,centeredChecks=0,centeredDuals=0;
for(let n=2;n<=8;n+=2)for(let it=0;it<8;it++){
  const N=n+2,plus=n,minus=n+1,mid=N/2,whole=(1<<N)-1,gs=Array.from({length:1+rnd(4)},()=>({a:Array.from({length:n},()=>rnd(31)-15),b:rnd(31)-15,w:1+rnd(6)})),
  W=gs.reduce((s,g)=>s+g.w,0),T=1+rnd(W),L=W+1;
  function gate(g){let A=g.a.reduce((s,x)=>s+x,0)-2*g.b+1;return {a:g.a.map(c=>2*c).concat([A+1,-A]),w:g.w};}
  const R=gs.map(gate),K=2*(1+Math.max(...R.map(g=>g.a.reduce((s,a)=>s+Math.abs(a),0))));
  function pos(g){return {a:g.a.map(x=>x+K),w:g.w};}
  const pa=R.map(pos), pp=Array(N).fill(0),pm=Array(N).fill(0); pp[plus]=1;pm[minus]=-1;
  const guard={a:pp.map(x=>x-K),w:L}, Jr=pos({a:pm,w:L}),Pr=pos({a:pp,w:L});
  ok(guard.a.every(x=>x<0)&&[...pa,Jr,Pr].every(g=>g.a.every(x=>x>0)),"centered orientation");
  function gt(x,A){return 2*lin(x,A)>A.reduce((r,w)=>r+w,0);}
  const sc=(x,G)=>G.reduce((s,g)=>s+(gt(x,g.a)?g.w:0),0);
  for(let x=0;x<=whole;x++){
    for(const g of [...pa,Jr,Pr,guard]){ok((g.a.reduce((s,v)=>s+v,0)&1)===1&&gt(x,g.a)!==gt(whole^x,g.a),"centered self-dual");centeredDuals++;}
    const u=x&((1<<n)-1),A=gs.reduce((s,g)=>s+(lin(u,g.a)>=g.b?g.w:0),0)>=T,B=wt(x),on=B===mid&&bit(x,plus)&&!bit(x,minus)&&A;
    ok((sc(x,[...pa,Jr,guard])>=2*L+T)===!!on,"centered parsimonious guard");
    ok((sc(x,[...pa,Jr,Pr])>=2*L+T)===(B>mid||!!on),"centered fully monotone offset");centeredChecks++;
  }
  centeredBuilds++;
}
console.log({centeredBuilds,centeredChecks,centeredDuals});