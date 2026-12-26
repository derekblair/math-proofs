// Replays the raw tilted-group identity and charged-count comparison in exact arithmetic.
// The identity omits exp(t) sqrt(u), whose ratio depends only on the active shifts.
let seed=271828, branches=0, groupBranches=0, groupIntros=0, scoreChecks=0;
function rand(n) { seed=(Math.imul(1664525,seed)+1013904223)>>>0; return (seed>>>8)%n; }
function gcd(a,b) { a=a<0n?-a:a; b=b<0n?-b:b; while(b){[a,b]=[b,a%b]} return a||1n; }
function q(a,b=1) { a=BigInt(a); b=BigInt(b); if(b===0n)throw Error("zero denominator"); if(b<0n){a=-a;b=-b;} const g=gcd(a,b); return [a/g,b/g]; }
const add=([a,b],[c,d])=>q(a*d+b*c,b*d), mul=([a,b],[c,d])=>q(a*c,b*d);
const div=([a,b],[c,d])=>q(a*d,b*c), pow=([a,b],k)=>q(a**BigInt(k),b**BigInt(k));
const eq=([a,b],[c,d])=>a*d===b*c, le=([a,b],[c,d])=>a*d<=b*c;
const sum=xs=>xs.reduce(add,q(0)), prod=xs=>xs.reduce(mul,q(1));
function raw(k,a,shift,D) {
  if(!k) return q(1);
  const f=prod(Array.from({length:k-1},(_,v)=>q(D*(v+1)-shift,D)));
  return div(pow(f,D), pow(a,D*k-shift));
}
for(let it=0;it<19000;it++){
  const n=3+rand(4), v=2+rand(n-1), D=4;
  const k=Array.from({length:n},()=>rand(4));
  const a=k.map(x=>q(x?1+rand(19):rand(20),4));
  const p=k.map(()=>0); for(let j=0;j<8;j++) p[rand(n)]++;
  const z=Array.from({length:v},()=>[q(1,8),q(1,2),q(1),q(2),q(4)][rand(5)]);
  const groupCount=k.slice(0,v).reduce((x,y)=>x+y,0);
  const counts=[groupCount,...k.slice(v)], budgets=[sum(a.slice(0,v).map((x,i)=>mul(x,z[i]))),...a.slice(v)];
  const probs=[sum(p.slice(0,v).map((x,i)=>mul(q(x,8),z[i]))),...p.slice(v).map(x=>q(x,8))];
  const shift=counts.map(()=>[-2,-1,0,1,2][rand(5)]), after=budgets.map((x,i)=>add(x,probs[i]));
  const beforeRaw=prod(counts.map((x,i)=>raw(x,budgets[i],shift[i],D)));
  const common=prod(counts.map((x,i)=>x?pow(div(budgets[i],after[i]),D*x-shift[i]):q(1)));
  for(let j=0;j<n;j++) if(p[j]){
    const i=j<v?0:j-v+1;
    const afterRaw=prod(counts.map((x,u)=>raw(x+(i===u),after[u],shift[u],D)));
    const direct=mul(pow(mul(q(p[j],8),j<v?z[j]:q(1)),D),div(afterRaw,beforeRaw));
    const local=counts[i]?pow(mul(q(D*counts[i]-shift[i],D),div(probs[i],after[i])),D):
      div(pow(probs[i],D),pow(after[i],D-shift[i]));
    // The aggregate formula splits into these proportions of its effective group probability.
    const split=pow(div(mul(q(p[j],8),j<v?z[j]:q(1)),probs[i]),D);
    if(!eq(direct,mul(mul(common,local),split))) throw Error("pseudo-label branch mismatch");
    branches++; if(j<v){groupBranches++;if(!groupCount)groupIntros++;}
  }
}
// Coarse exp(D) with fixed counts and variable time and charged budgets:
function score(t,k,a){
  const K=k.reduce((x,y)=>x+y,0), A=sum(a);
  return mul(prod(k.map((x,i)=>x?pow(div(q(x),a[i]),x):q(1))),t===K?q(1):pow(div(q(t-K),add(q(t),q(-A[0],A[1]))),t-K));
}
for(let it=0;it<6100;it++){
  const k=[2+rand(23),rand(7),rand(7)];
  const a=[q(1,k[0]<8?4:1),q(k[1]?1:0,4),q(k[2]?1:0,4)];
  // The distinguished count has a strong ratio even after its budget is increased.
  const b=[q(k[0],8),a[1],a[2]], K=k.reduce((x,y)=>x+y,0), t0=Math.max(K,12)+rand(12), t1=t0+1+rand(12);
  const s0=score(t0,k,a),s1=score(t1,k,a),s2=score(t1,k,b);
  if(!le(s2,s1)||!le(s1,s0)) throw Error("fixed-count monotonicity mismatch");
  const step=[b[0],add(b[1],q(1,4)),b[2]];
  // e^(2/4) < 5/3. The analytic derivative upper is two, not this loose rational fixture.
  if(!le(score(t1,k,step),mul(s2,q(5,3)))) throw Error("tiny-budget displacement mismatch");
  scoreChecks+=3;
}
if (branches!==73898 || groupBranches!==57445 || groupIntros!==503 || scoreChecks!==18300) throw Error('fixture coverage changed');
console.log({branches,groupBranches,groupIntros,scoreChecks});
