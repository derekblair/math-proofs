import assert from "node:assert/strict";
let pairs=0;
for(let m=0;m<=50;m++)for(let x=-m;x<=3*m;x++)for(let y=-m;y<=3*m;y++){
    assert(8*x*y*(x+y+m)<=7*(x*x*(x+m)+y*y*(y+m)));
    pairs++;
}
let points=0;
// Evaluate the scaled cubic certificate at all 2,501 rational grid points.
const d=10000n;
for(let a=2500n;a<=5000n;a++){
 const p=-13750n*a**3n+8375n*a*a*d-1500n*a*d*d+64n*d**3n;
 assert(p<0n);
 // Two formulas after multiplying by common denominator.
 assert.equal(1331n*p,-1441n*d**3n-125n*11n*(11n*a-3n*d)**2n*(110n*a-7n*d));
 points++;
}
console.log({pairs,points});
