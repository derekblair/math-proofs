"use strict";
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const d=gcd(a,b);return[a/d,b/d];};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d), mul=([a,b],[c,d])=>Q(a*c,b*d);
const sub=(a,[c,d])=>add(a,[-c,d]), lt=([a,b],[c,d])=>a*d<c*b, ceil=([a,b])=>(a+b-1n)/b;
const times=(q,a)=>mul(q,Q(a)), square=q=>mul(q,q), str=([a,b])=>a+"/"+b;
function need(ok,s){if(!ok)throw Error(s);}
function arithmetic(){
  const out={}, ks=[];
  for(let s=2n;s<=6n;s++){
    const eta=s+2n,R=add(add(Q(1,16),Q(eta,4)),Q(3n*eta*eta,2)), L=add(Q(3n*eta,4),Q(1,12));
    const K=14n+3n*s+s*s+ceil(add(R,mul(Q(9,4),square(L))));
    ks.push(K.toString());
    const n=128n*(s+3n)**2n;
    need(n*n-6n*n+72n>=72n*eta*n,"M≤C");
    need((n-12n)**2n>=72n*s*n,"core fits");
    need(!lt(times(sub(Q(2,27),Q(35,864)),n),add(Q(3),Q(s,6))),"low d slack");
  }
  out.K=ks;need(ks[1]==="104","K3");
  const eta=Q(49,16),R=add(add(Q(1,16),mul(Q(1,4),eta)),mul(Q(3,2),square(eta)));
  const L=sub(mul(Q(3,4),eta),Q(5,36));
  need(lt(add(add(Q(22),R),times(square(L),2)),Q(47)),"s2 sharpen");
  const delta=[];for(const [s,C] of [[2n,Q(1,3)],[3n,Q(3,5)],[4n,Q(5,8)]]){
    const k=add(Q(1,2),mul(Q(s-1n,s),C));delta.push(str(mul(Q(1,9),sub(Q(1),k))));
  }
  need(delta.join()==="1/27,1/90,1/288","gap coefficients");out.delta=delta;
  need(2n**64n>65n**7n&&66n**7n<2n*65n**7n,"log tail");
  for(const [s,x,A,B,C] of [
    [2,14100n,sub(Q(1,27),Q(1,59)),add(Q(236),Q(137,3)),12],
    [3,500000n,sub(Q(1,90),Q(9,1732)),add(Q(2598),Q(308,3)),15],
  ]){
    const f=n=>sub(sub(times(A,n*n),times(B,n)),Q(C));
    need(lt(Q(2),f(x))&&lt(f(x),f(x+1n))&&lt(Q(0),A),"tail "+s);
    out["gap"+s]=str(f(x));out["step"+s]=str(sub(f(x+1n),f(x)));
  }
  for(let w=0n;w<=80n;w++)for(let p=0n;p<=w;p++)for(let k=0n;k<=w;k++){
    const e=w-p,y=w-k;
    for(const [s,c,charge] of [[2n,Q(1,3),add(Q(e*p),Q(p*p,4))],[3n,Q(3,5),add(add(Q(e*e,2),Q(3n*e*p,2)),Q(3n*p*p,8))],[4n,Q(5,8),add(add(Q(e*e,2),Q(3n*e*p,2)),Q(p*p,2))]]){
      const cap=times(c,w*w),K=add(Q(1,2),mul(Q(s-1n,s),c)), raw=Q(s*y*y,2);
      need(!lt(cap,charge),"pair bound");
      const structural=add(Q(w*w-y*y,2),lt(raw,cap)?raw:cap);
      need(!lt(times(K,w*w),structural),"combined cap");
    }
  }
  out.pairGrid="180441 exact parameter triples, three charges each";return out;
}
function rows(n,d){
 const out=[];function g(a){if(a.length===d){out.push(a);return;}for(let i=0;i<n;i++)g(a.concat(i));}g([]);return out;
}
const m4=x=>x&3, eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
function U4(a,b){return[m4(a[0]+b[0]),m4(a[1]+b[1]),m4(a[2]+b[2]+a[0]*b[1])];}
function U2pair(a,b){return[a[0]^b[0],a[1]^b[1],a[2]^b[2]^(a[0]&b[1]),a[3]^b[3],a[4]^b[4],a[5]^b[5]^(a[3]&b[4])];}
function lifts(){
 const H4=rows(4,3),K=rows(2,6); let checks=0,n4=0,n2=0,ann4=0,ann2=0;
 for(const [l,m] of rows(4,2)){
  const f=([a,b,c])=>[b,a,m4(a*b-c+l*a+m*b)];
  need(eq(f([0,0,1]),[0,0,3]),"cyclic D inverse");
  for(const x of H4)for(const y of H4){need(eq(f(U4(x,y)),U4(f(x),f(y))),"cyclic lift");checks++;}
  n4++;if(!(l&1))ann4++;
 }
 for(const c0 of rows(2,4))for(const c1 of rows(2,4)){
  const f=([a,b,c,d,e,f])=>[d,e,f^(a&c0[0])^(b&c0[1])^(d&c0[2])^(e&c0[3]),a,b,c^(a&c1[0])^(b&c1[1])^(d&c1[2])^(e&c1[3])];
  need(eq(f([0,0,1,0,0,0]),[0,0,0,0,0,1]),"elementary D swap");
  for(const x of K)for(const y of K){need(eq(f(U2pair(x,y)),U2pair(f(x),f(y))),"elementary lift");checks++;}
  n2++;if(!c0[0]&&!c1[0])ann2++;
 }
 need(n4===16&&ann4===8&&n2===256&&ann2===64,"annihilators");
 return {checks,n4,ann4,n2,ann2};
}
console.log(JSON.stringify({arithmetic:arithmetic(),lifts:lifts()}));
