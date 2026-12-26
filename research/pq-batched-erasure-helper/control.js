'use strict';
const ok=(tag,x)=>{if(!x)throw Error(tag);};
const bits=n=>Array.from({length:1<<n},(_,i)=>i);
const ix=(x,i)=>(x>>i)&1;
const fold=a=>a.reduce((x,y)=>x^y,0);
let goodFibres=0,largest=0,largestConditional=0;
for(let cap=1;cap<(1<<16);cap++) {
  const F=bits(4).filter(x=>ix(cap,x));
  if(F.length%2)continue;
  const p=new Map(F.map(x=>[x,x]));
  const root=x=>{while(p.get(x)!==x)x=p.get(x);return x;};
  for(const u of [0,1])for(const v of [2,3]){
    const D=new Map();
    for(const x of F){
      const t=2*ix(x,u)+ix(x,v);
      if(D.has(t))p.set(root(x),root(D.get(t)));else D.set(t,x);
    }
  }
  const R=[...new Set(F.map(root))];
  for(const mask of bits(R.length)){
    const M=x=>ix(mask,R.indexOf(root(x)));
    if([0,2].every(k=>[0,1].every(b=>F.filter(x=>ix(x,k)===b).reduce((s,x)=>s+1-2*M(x),0)===0))){
      goodFibres++; largest=Math.max(largest,F.length);
      largestConditional=Math.max(largestConditional,F.filter(x=>M(x)===0).length,F.filter(x=>M(x)===1).length);
      break;
    }
  }
}
ok('nonlinear raw helper fibres sharp',largest===4 && largestConditional===2);
const labels=[[0,1],[0,2],[1,2]];
const hist=[[0],[1],[2],...[0,1,2].flatMap(a=>[0,1,2].filter(b=>b!==a).map(b=>[a,b]))];
let privacyCases=0, rows=0;
for(const path of hist)for(const target of path)for(const prescribed of [false,true]){
  const seen=new Map();
  for(const x of bits(prescribed?15:12)){
    const masks=labels.map((C,i)=>[0,1].map(j=>C.map((a,k)=>[a,ix(x,4*i+2*j+k)])));
    const original=masks.map(bank=>fold(bank.map(a=>a[0][1])));
    const keys=original.map((b,i)=>prescribed?ix(x,12+i):b);
    const H=masks.flatMap((banks,i)=>banks.map(A=>A[0][1]^A[1][1])).concat(
      prescribed?keys.map((k,i)=>k^original[i]):[]).join('');
    const live=masks.flatMap(banks=>banks.flatMap((A,j)=>A.filter(([a])=>j>=path.length||!labels[path[j]].includes(a)).map(([,b])=>b))).join('');
    for(let i=0;i<labels.length;i++)if(!path.includes(i)){
      const out=fold(masks[i].map((A,j)=>{
        const k=A.findIndex(([a])=>j>=path.length||!labels[path[j]].includes(a));
        ok('available bank copy',k>=0);
        return A[k][1]^(k?(A[0][1]^A[1][1]):0);
      }))^(prescribed?(keys[i]^original[i]):0);
      ok('all surviving copy decryption',out===keys[i]);
    }
    const view=H+'/'+live+'/'+keys.filter((a,i)=>i!==target).join('');
    if(!seen.has(view))seen.set(view,[0,0]);seen.get(view)[keys[target]]++;rows++;
  }
  ok('whole public helper, known live pads, all other object keys decoupled', [...seen.values()].every(([a,b])=>a===b));
  privacyCases++;
}
const choose=(n,k)=>{let a=1n;for(let j=1n;j<=BigInt(k);j++)a=a*(BigInt(n)+1n-j)/j;return a;};
const s=12,w=6,r=31,N=512,L=N*r*w,m=r*s;
ok('exact lower applies under actual live anchor',N-Number(choose(s-1,w-1))===50&&50>r-1);
const old=L*1120, new0=m*1088+N*r*(w-1)*32, new1=new0+N*32;
ok('cost table',L===95232&&m===372&&old===106659840&&new0===2944256&&new1===2960640&&m*32===11904);
const out=[
  'Nonempty nonlinear helper fibres checked against all transversals: 65535',
  'Admissible nonempty fibres: '+goodFibres+' (maximum 4; maximum at fixed key 2)',
  'Ideal full-snapshot and all-other-key privacy cases: '+privacyCases,
  'Exact independent-mask worlds checked: '+rows,
  'Actual-history lower receiver and full native/cached cost arithmetic: PASS',
].join('\n')+'\n';
process.stdout.write(out);
