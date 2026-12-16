'use strict';
function selector(n,O1,O2,E) {
  const h=n/2;const out=[];
  for(const P of [[O1,O2],[O2,O1]]) for(const a of P[0])for(const b of P[1]){
    const red=[];
    const A=a/2,B=b/2,interval=(B-A+h)%h;
    for(let j=0;j<h;j++){
      const offset=(j-A+h)%h;
      red.push([2*j+1,offset<interval?(2*j+2)%n:2*j]);
    }
    const deg=Array(n).fill(0);for(const [x,y] of red){deg[x]++;deg[y]++;}
    if(deg[a]||deg[b]!==2||deg.some((x,j)=>j!==a&&j!==b&&x!==1))throw Error('selector');
    const O=[];
    for(const [cyc,v] of [[P[0],a],[P[1],b]]) {
      const j=cyc.indexOf(v);let pre=deg[v]/2;
      for(let t=0;t<cyc.length;t++){
        const q=(j+t)%cyc.length,w=cyc[q],z=cyc[(q+1)%cyc.length],p=deg[w]-pre;
        if(p!==0&&p!==1)throw Error('blue recurrence');
        if(!p)O.push([w,z]);pre=p;
      }
    }
    for(let t=0;t<2;t++){
      const m=Array.from({length:n},(_,i)=>i), f=x=>{while(m[x]!==x)x=m[x];return x;};let nc=n;
      function edge(x,y){const u=f(x),v=f(y);if(u!==v){m[u]=v;nc--;}}
      for(const [x,y] of red)edge(x,y);
      for(const [x,y] of O)edge(x,y);
      for(let k=t;k<E.length;k+=2)edge(E[k],E[(k+1)%E.length]);
      out.push([a,b,t,nc]);
    }
  }
  return out;
}

let cases=0,checked=0;
for(let m=5;m<=37;m+=2){
 const n=4*m,A=Array.from({length:m},(_,i)=>4*i),B=A.map(x=>x+2),E=Array.from({length:2*m},(_,i)=>2*i+1);
 const rows=selector(n,A,B,E);if(rows.length!==4*m*m||rows.some(x=>x[3]===1))throw Error('connected phase');
 const P=[0,...E.slice(2).reverse(),...B.slice(1),B[0],E[0],E[1],...A.slice(1)];
 const key=(a,b)=>Math.min(a,b)*n+Math.max(a,b),blue=new Set([A,B,E].flatMap(L=>L.map((x,i)=>key(x,L[(i+1)%L.length]))));
 let red=0; if(new Set(P).size!==n||P[1]!==n-1)throw Error('alternate coverage');
 for(let k=0;k<n;k++){const a=P[k],b=P[(k+1)%n];if((a+1)%n===b||(b+1)%n===a)red++;else if(!blue.has(key(a,b)))throw Error('edge invalid');}
 if(red!==4)throw Error('not protected four-red');
 cases++;checked+=rows.length;
}
console.log(JSON.stringify({cases,checked}));
