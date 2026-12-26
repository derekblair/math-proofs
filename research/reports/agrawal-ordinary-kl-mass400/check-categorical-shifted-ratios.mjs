// Exact raw-factorial branch ratios; common exp(t) sqrt(u) factor omitted.
let checks=0, old=0, fresh=0, seed=20261202;
function rand(n) { seed=(1664525*seed+1013904223)>>>0; return (seed>>>8)%n; }
const Q=(a,b=1)=>[BigInt(a),BigInt(b)];
const mul=([a,b],[c,d])=>[a*c,b*d], div=([a,b],[c,d])=>[a*d,b*c];
const pow=([a,b],m)=>[a**BigInt(m),b**BigInt(m)], eq=([a,b],[c,d])=>a*d===b*c;
function raw(k,a,s,D) {
  if (!k) return Q(1);
  let f=Q(1);
  for (let j=1;j<k;j++) f=mul(f,Q(D*j-s,D));
  return div(pow(f,D),pow(Q(a,8),D*k-s));
}
for (let it=0;it<36000;it++) {
  const d=2+rand(5), D=2+rand(5), k=Array.from({length:d},()=>rand(5));
  const a=k.map(j=>j?1+rand(19):rand(20)), s=k.map(()=>rand(2)), p=k.map(()=>0);
  if (k.every(j=>j===0)) { k[0]=1; a[0]=Math.max(1,a[0]); }
  for (let j=0;j<8;j++) p[rand(d)]++;
  let P=Q(1), H=Q(1);
  for (let i=0;i<d;i++) if(k[i]) {
    P=mul(P,pow(Q(a[i],a[i]+p[i]),D*k[i]-s[i]));
    H=mul(H,raw(k[i],a[i],s[i],D));
  }
  for (let i=0;i<d;i++) if (p[i]) {
    let A=Q(1);
    for (let j=0;j<d;j++) A=mul(A,raw(k[j]+(i===j),a[j]+p[j],s[j],D));
    const branch=k[i]?pow(mul(Q(D*k[i]-s[i],D),Q(p[i],a[i]+p[i])),D):
      mul(pow(Q(p[i],8),D),pow(Q(8,a[i]+p[i]),D-s[i]));
    if (!eq(mul(pow(Q(p[i],8),D),div(A,H)),mul(P,branch))) throw Error("branch mismatch");
    checks++; if(k[i]) old++; else fresh++;
  }
}
if (checks!==123964 || old!==99578 || fresh!==24386) throw Error("fixture coverage changed");
console.log({checks,old,fresh});
