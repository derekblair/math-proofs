// Exact finite arithmetic checks for the two-power decision reduction.
const assert = require("node:assert/strict");
const N=180;
const P=Array.from({length:N+1},(_,i)=>2n**BigInt(i));
const Q=Array.from({length:N+1},(_,i)=>3n**BigInt(i));
const slices={powerBand:[], constantBand:[], thinBand:[], onMonomial:[], curvedException:[], fractionalThin:[], fractionalEquality:[]};
let points=0, curvedComparisons=0;
for(let m=1;m<=N;m++) for(let n=1;n<=N;n++){
  const a=P[m], b=Q[n]; // x=1/a and y=1/b.
  points++;
  // x^(3/2) < y < x^(1/2), by squaring positive quantities.
  if (a*a*a>b*b && a<b*b) slices.powerBand.push([m,n]);
  // (4/3)x² < y < (7/5)x², an open band with coincident Puiseux exponents.
  if (3n*a*a>4n*b && 5n*a*a<7n*b) slices.constantBand.push([m,n]);
  // x < y <= x+x²/2, excluded since the integer gap gives y-x >= xy.
  if (a>b && 2n*a*(a-b)<=b) slices.thinBand.push([m,n]);
  // y = kx, k=2^72/3^42, which has exactly one positive grid point.
  if (a*Q[42]===b*P[72]) slices.onMonomial.push([m,n]);
  // y = x+(40/3)x² possesses an off-monomial finite exception.
  if(3n*a*a===b*(3n*a+40n)) slices.curvedException.push([m,n]);
  // Exclude the thin genuine Puiseux band sqrt(x³)<y<=sqrt(x³+x^6/2).
  const a3=a*a*a,b2=b*b;
  if(a3>b2&&2n*a3*(a3-b2)<=b2)slices.fractionalThin.push([m,n]);
  // One exact point on y=(2^54/3^42)x^(3/2).
  if(a3*Q[42]*Q[42]===b2*P[54]*P[54])slices.fractionalEquality.push([m,n]);
  for(const [u,v,w] of [[4n,3n,5n],[7n,5n,-2n],[3n,4n,1n],
                       [P[72],Q[42],1n],[1n,1n,1n]]){
    // Compare y with (u/v)x²[1+(w/v)x].
    const lead=v*a*(v*a*a-u*b);
    const full=lead-u*w*b;
    const direct=v*v*a*a*a-u*b*(v*a+w);
    assert.equal(Math.sign(Number(full>0n)-Number(full<0n)),
                 Math.sign(Number(direct>0n)-Number(direct<0n)));
    if((v*a*a-u*b===0n)) assert.equal(full===0n,w===0n);
    if(lead>0n ? lead>(u*w*b<0n?-u*w*b:u*w*b)
               : -lead>(u*w*b<0n?-u*w*b:u*w*b))
      assert.equal(full>0n,lead>0n);
    curvedComparisons++;
  }
}
assert(slices.powerBand.length>0);
assert(slices.constantBand.length>0);
assert.deepEqual(slices.thinBand,[]);
assert.deepEqual(slices.onMonomial,[[72,42]]);
assert.deepEqual(slices.fractionalThin,[]);
assert.deepEqual(slices.fractionalEquality,[[36,42]]);
assert(slices.curvedException.some(([m,n])=>m===3&&n===1));
console.log(points, curvedComparisons, Object.fromEntries(
  Object.entries(slices).map(([name,hits])=>[name,[hits.length,hits[0]??null]])));
