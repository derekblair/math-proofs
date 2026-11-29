'use strict';
const A = require('node:assert/strict');
const subsets = m => {
  const a=[]; let s=m;
  for(;;){a.push(s);if(s===0)return a;s=(s-1)&m;}
};
let tested=0, walls=0;
for(let n=1;n<=7;n++){
  const U=(1<<n)-1;
  for(const e of subsets(U).filter(x=>x.toString(2).replaceAll('0','').length<=2)){
    const m=U^e;
    for(let q=1;q<=3;q++){
      const p=Array.from({length:q},()=>0);
      for(let i=0;i<n;i++)if(m>>i&1)p[i%q]|=1<<i;
      if(q>1&&n%2===0)p[1]|=p[0];
      const out=new Set(), domains=subsets(e), rhs=subsets(m);
      const go=(xs,i)=>{
        if(i<q){for(const d of domains)go([...xs,p[i]|d],i+1);return;}
        for(const a of rhs){
          const y=e|a, z=xs.map(x=>x&y), key=z.join(',');
          A.ok(!out.has(key));out.add(key);
          A.deepEqual(xs,z.map((x,j)=>p[j]|(x&e)));
          A.equal(y,e|z.reduce((v,x,j)=>v|(x&p[j]),0));
          tested++;
        }
      };
      go([],0);A.equal(out.size,domains.length**q*rhs.length);walls++;
    }
  }
}
for(let i=0n;i<50000n;i++){
  const n=64000000n+i*i,t=20n*n+i+1n;
  A.ok(1931n*t>38000n*n);
  A.ok(1195n*t>17600n*n);
  A.ok(31n*n>108000000n);
}
console.log(JSON.stringify({walls,tested,marginCases:50000}));
