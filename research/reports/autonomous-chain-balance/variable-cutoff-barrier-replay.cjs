// Literal enumeration for m=1..6; checks both formulas.
let checks=0,rankChecks=0;
for(let m=1;m<=6;m++){
  const n=m+4,z=n-1;
  let f=Array.from({length:n},()=>Array(n).fill(0)),g=Array.from({length:n},()=>Array(n).fill(0)),byRank=Array.from({length:n},()=>Array.from({length:n},()=>Array(n).fill(0))),fact=1;
  for(let j=1;j<=m;j++)fact*=j;
  let P=Array(n).fill(0); P[1]=P[2]=1; P[z]=(1<<1)|(((1<<z)-1)&~7);
  function rec(mask,w){
    if(mask===(1<<n)-1){
      const i=w.indexOf(1),u=i-w.indexOf(0),v=w.indexOf(z)-i;
      f[u][v]++; byRank[i+1][u][v]++; if(i===n-3)g[u][v]++; return;
    }
    for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(P[j]&~mask))rec(mask|1<<j,[...w,j]);
  }
  rec(0,[]);
  for(let u=1;u<n;u++)for(let v=1;v<n;v++){
    const s=u+v,expected=fact*((s<=m+3?s-2:0)+(s<=m+2?1:0)),
      cond=fact*(u<=m+1?(v===1?1:v===2?u:0):0);
    if(f[u][v]!==expected||g[u][v]!==cond)throw Error(JSON.stringify({m,u,v,expected,cond}));
    checks++;
  }
  for(let r=1;r<n;r++)for(let u=1;u<n;u++)for(let v=1;v<n;v++){
    const expected=u<r?fact*((v===n-r-1?1:0)+(v===n-r?n-r+u-2:0)):0;
    if(byRank[r][u][v]!==expected)throw Error(JSON.stringify({m,r,u,v,expected}));
    rankChecks++;
  }
}
console.log({checks,rankChecks,status:"PASS"});
