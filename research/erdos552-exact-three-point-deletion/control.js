'use strict';
const assert = require('node:assert/strict');
const range = n => Array.from({length:n}, (_,i) => i);
const sum = a => a.reduce((x,y) => x+y, 0);
const totals = {triples:0, minimizing:0, restrictions:0, rows:0, tightRows:0, activeUnitDeletions:0};
for (const [q, poly] of [[4,7],[8,11],[16,19]]) {
  const mul = (x,y) => {
    let z = 0;
    while (y) { if (y&1) z^=x; y>>=1; x<<=1; if (x&q) x^=poly; }
    return z;
  };
  const P=[];
  for (let x=0;x<q;x++) for (let y=0;y<q;y++) P.push([1,x,y]);
  for (let y=0;y<q;y++) P.push([0,1,y]);
  P.push([0,0,1]);
  const U=range(P.length);
  const dot=(x,y)=>mul(x[0],y[0])^mul(x[1],y[1])^mul(x[2],y[2]);
  const A=P.map((x,i)=>Uint8Array.from(P,(y,j)=>Number(i!==j && dot(x,y)===0)));
  const abs=P.map(x=>Number(dot(x,x)===0));
  const deg=A.map(r=>sum(r));
  for(const u of U) assert.equal(deg[u],q+1-abs[u]);
  assert.equal(sum(abs),q+1);
  assert.equal(sum(deg)/2,q*(q+1)**2/2);
  const fixed=[]; let min=Infinity, count=0, total=0;
  for (const i of U) for (let j=i+1;j<U.length;j++) for (let k=j+1;k<U.length;k++) {
    const loss=deg[i]+deg[j]+deg[k]-A[i][j]-A[i][k]-A[j][k];
    const eq=abs[i]+abs[j]+abs[k]===2 && A[i][j]+A[i][k]+A[j][k]===2;
    if ((loss===3*q-1)!==eq || loss<3*q-1) throw Error('triple loss');
    if (eq || (i*53+j*73+k*101)%12001===0) { if(fixed.length<30) fixed.push([i,j,k]); }
    min=Math.min(min,loss); count+=Number(eq); total++;
  }
  assert.equal(min,3*q-1);
  assert.equal(count,q*(q+1)/2);
  totals.triples+=total; totals.minimizing+=count;
  console.log('q',q,'triples',total,'minimum',min,'minimizing',count);
  for (const triple of fixed) {
    const V=U.filter(u=>!triple.includes(u)), ns=A.map(row=>V.filter(u=>row[u]));
    const z=ns.map(xs=>q+1-xs.length);
    const W=V.filter(v=>z[v]===0), L=V.filter(v=>z[v]>0);
    const az=ns.map(xs=>sum(xs.map(v=>z[v]))), r=ns.map(xs=>xs.filter(v=>z[v]>0).length);
    const zero=Array.from({length:U.length},()=>[]);
    V.forEach(v=>{
      for(const u of V) if(u!==v){
        const k=ns[v].filter(x=>A[u][x]).length;
        assert.ok(k<=1);
        if(k===0)zero[v].push(u);
      }
      assert.equal(zero[v].length,q*z[v]+az[v]-3);
      if(z[v]===0) assert.ok(az[v]>=4);
    });
    const delta=sum(V.map(v=>z[v])), c=delta-4*q, sigma=sum(L.map(v=>z[v]-1));
    const eta=sum(W.map(v=>az[v]-4)), chi=sum(L.map(v=>z[v]*(z[v]-1))), omega=sum(L.map(v=>z[v]*r[v]));
    assert.equal(eta+chi+omega,(c+12)*q+4*c+8-4*sigma);
    const tight=W.filter(v=>az[v]===4), partner=v=>zero[v][0];
    for(const u of tight){
      assert.equal(A[u][partner(u)],1);
      for(const v of tight) assert.equal(A[u][partner(v)],A[partner(u)][v]);
    }
    const Z=tight.filter(u=>z[partner(u)]>0), X=[...new Set(Z.map(partner))];
    for(const u of Z) assert.deepEqual(ns[u].filter(v=>X.includes(v)),[partner(u)]);
    for(const x of X.filter(v=>z[v]===1)){
      const S=ns[x].filter(v=>!Z.includes(v)), e=S.length;
      const covered=X.filter(v=>x!==v&&!zero[x].includes(v)).length;
      assert.ok(covered>=X.length+2-az[x]-e);
      assert.ok(covered<=sum(S.map(v=>r[v]-1)));
      const remaining=W.filter(v=>!S.includes(v)&&S.every(u=>!A[u][v])).length;
      assert.ok(remaining>=W.length-e*q+X.length+2-2*e);
      totals.activeUnitDeletions++;
    }
    totals.restrictions++; totals.rows+=V.length; totals.tightRows+=tight.length;
  }
}
console.log(totals);
