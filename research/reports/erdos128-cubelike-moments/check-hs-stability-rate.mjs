import assert from 'node:assert/strict';
// Check the constants in the direct local-flag rounding proof, in rational arithmetic.
const F=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+c*b,b*d];
const neg=([a,b])=>[-a,b];
const sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c];
const lt=([a,b],[c,d])=>a*d<c*b;
const le=(a,b)=>!lt(b,a);
const pow=(a,n)=>Array.from({length:n}).reduce(x=>mul(x,a),F(1));
const sum=xs=>xs.reduce(add,F(0));
const one=F(1),a=F(11,50),c=F(3,50),h=sub(a,c),q=F(13,100),eps=F(1,10000),tau=F(1,200),e=F(1,10n**16n);
assert(lt(div(one,pow(q,3)),F(500)));
assert(lt(div(add(F(2),mul(F(1000),pow(c,2))),pow(F(2,25),2)),F(1000)));
assert(le(mul(h,F(1,100)),sub(pow(a,2),mul(c,sub(one,a)))));
assert(le(sub(pow(a,2),mul(c,sub(one,a))),mul(h,F(1,100))));
const bad=mul(F(2),pow(div(e,eps),2));
const near= sub(F(1,100),div(mul(eps,add(add(F(2),a),c)),h));
assert(lt(tau,sub(sub(near,pow(div(eps,F(3,1000)),2)),bad)));
assert(lt(add(mul(F(2),eps),F(6,1000)),F(1,100)));
assert(lt(F(7,50),sub(sub(a,eps),F(2,100))));
assert(lt(add(mul(F(1600),e),mul(F(2),bad)),mul(F(2000),e)));
assert(lt(mul(F(6000),e),pow(tau,3)));
assert(lt(div(F(2001),tau),F(500000)));
assert(lt(add(div(F(4000),tau),div(F(2001),pow(tau,2))),F(100000000)));
assert(lt(mul(F(201000000),e),tau));
assert(lt(div(add(F(100000000),mul(F(57,25),F(500000))),h),F(700000000)));
assert(lt(mul(F(100n*200n*700000000n),e),one));
assert(lt(mul(F(100n*(100000000n+200n*700000000n)),e),one));
const moved=mul(F(101,2),mul(F(100n*700000000n),e));
assert(lt(add(mul(F(1000),e),moved),mul(F(4000000000000n),e)));
const halfEdge=mul(F(175),pow(add(F(1,100),mul(F(700000000),e)),2));
assert(lt(sum([halfEdge,mul(F(2000),e),mul(F(70000000000n),e)]),F(1,50)));
let rectangles=0;
for(let m=1;m<=3;m++)for(let n=1;n<=4;n++){
 for(let mask=0;mask<(1<<(m*n));mask++){
  const bit=(i,j)=>(mask>>(i*n+j))&1;
  let k=0,R=0,C=0;
  for(let i=0;i<m;i++)for(let j=0;j<n;j++){
   k+=bit(i,j);
   for(let r=0;r<m;r++)R+=bit(i,j)!==bit(r,j);
   for(let t=0;t<n;t++)C+=bit(i,j)!==bit(i,t);
  }
  assert(Math.min(k,m*n-k)*m*n<=2*k*(m*n-k));
  assert(2*k*(m*n-k)<=R*n+C*m);
  rectangles++;
 }
}
console.log(JSON.stringify({rectangles,arithmetic:'exact rationals'}));
