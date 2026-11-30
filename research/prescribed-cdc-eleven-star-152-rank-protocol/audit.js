const fs = require('node:fs'), assert = require('node:assert/strict');
const H=[1,2,3], B=[0,1], M=4;
function sequences(alphabet,n){
  if(!n)return [[]];
  return sequences(alphabet,n-1).flatMap(p=>alphabet.map(x=>[...p,x]));
}
// Literal, rather than recursively composing transfer matrices.
function value(w) {
  const C=Array(9).fill(0), D=Array(4).fill(M);
  for (const seq of sequences(H,w.length+1)) {
    if(seq.slice(1).some((x,i)=>x===seq[i]))continue;
    let q=0;
    for(let i=0;i<w.length;i++)if(w[i]===1)q^=seq[i]^seq[i+1];
    C[(seq[0]-1)*3+seq.at(-1)-1] |= 1<<q;
  }
  for(const seq of sequences(B,w.length+2)){
    let c=0;
    for(let i=0;i<w.length;i++)c+=+(seq[i+1]!==w[i]);
    for(let i=1;i<seq.length;i++)c+=+(seq[i]!==seq[i-1]);
    const j=2*seq[0]+seq.at(-1);
    D[j]=Math.min(D[j],c);
  }
  return C.concat(D);
}
const cert = fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(line=>{
  const [q,...nums]=line.split(/\s+/);
  return [q==='-'?[]:[...q].map(Number),nums.map(Number)];
});
const set=new Set(cert.map(x=>x[1].join(',')));
assert.equal(set.size,42);
for(const [w,s] of cert){
  assert.deepEqual(value(w),s);
  for(const b of B)assert(set.has(value([...w,b]).join(',')));
}
let checked=0;
for(let n=0;n<=6;n++)for(const seq of sequences(B,n)){
  assert(set.has(value(seq).join(',')));checked++;
}
console.log('independent literal certificate representative+successor and unrestricted words through length 6:',cert.length,checked);
