'use strict';
const A = require('node:assert/strict');
let seed = 1720381n;
function rnd(k) { seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n); return Number((seed>>32n)%BigInt(k)); }
const pop = m => m === 0 ? 0 : 1 + pop(m & (m-1));
const inside = (x,y) => (x&y)===x;
let valid=0, subfibers=0, rankTwoTraces=0;
for(let trial=0;trial<16000;trial++){
  const concurrent = !!(trial%2);
  const lines=concurrent ? [7,25,97] : [3,12,48];
  const core=lines.reduce((a,b)=>a|b,0);
  const start=concurrent?7:6, e=1+rnd(4), full=(1<<(start+e))-1, E=full^core;
  const planes=[lines[0]|lines[1],lines[0]|lines[2],lines[1]|lines[2]];
  const gen=new Set([0,...lines,...planes]);
  if(trial%3===0) gen.add(E);
  for(let i=0;i<start;i++) gen.add(1<<i);
  for(const p of planes) for(let j=0;j<6;j++) gen.add(p|(rnd(1<<e)<<start));
  for(let j=0;j<4;j++) {
    const m=core|(rnd(1<<e)<<start);
    if(m!==full) gen.add(m);
  }
  for(let j=0;j<4;j++) {
    const m=rnd(full+1);
    if(m!==full) gen.add(m);
  }
  const g=new Set([0]);
  for(const x of gen){for(const y of [...g]) g.add(x&y);g.add(x);}
  const sets=[...g].sort((x,y)=>pop(x)-pop(y));
  const rank=new Map();
  for(const x of sets) rank.set(x,x===0?0:1+Math.max(...sets.filter(y=>y!==x&&inside(y,x)).map(y=>rank.get(y))));
  if(Math.max(...rank.values())>5 || lines.some(x=>rank.get(x)!==2) || planes.some(x=>rank.get(x)!==3)) continue;
  valid++;
  const C=x=>planes.filter(p=>inside(p,x)).length;
  const J=sets.filter(x=>C(x)===3).length;
  const S=sets.filter(x=>C(x)===1).length;
  const R=sets.filter(x=>!lines.some(h=>inside(h,x))).length;
  A.ok(sets.every(x=>C(x)!==2));
  A.ok(J<=e+1);
  A.equal(sets.reduce((a,x)=>a+lines.filter(h=>inside(h,x)).length,0),sets.length-R+S+2*J);
  for(const p of planes){
    const pure=sets.filter(x=>C(x)===1&&inside(p,x));
    for(const x of pure) A.equal(x&core,p);
    for(let i=start;i<start+e;i++){
      A.ok(pure.filter(x=>inside(1<<i,x)).length<=e);
      subfibers++;
    }
  }
  for(const w of sets.filter(x=>inside(E,x)&&rank.get(x)<=2)){
    A.ok(new Set(sets.map(x=>x&E)).size<=e+2);
    rankTwoTraces++;
  }
}
A.ok(valid>100 && subfibers>100 && rankTwoTraces>0);
for(let i=0;i<50000;i++){
  const n=64000000n+BigInt(i<1000?i:rnd(2000000000));
  const t=12n*n+BigInt(rnd(100000));
  // Difference between t-(11/5)n-10-270t/n and max{n,(2t+5n)/3}.
  A.ok(5n*n*t-16n*n*n-50n*n-1350n*t>0);
  A.ok(5n*n*t-58n*n*n-150n*n-4050n*t>0);
  A.ok(5n*n+10820n<9n*n+10n);
  A.ok(89n*n-10n*n-100n>10n*n+200n);
}
console.log(JSON.stringify({valid,subfibers,rankTwoTraces,marginCases:50000}));
