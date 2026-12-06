// Signed, exact replay of Fischer's one-step identity and both tiled traces.
let seed=84123,recursions=0,traceFixtures=0,tileOrigins=0;
const seq=n=>Array.from({length:n},(_,i)=>i);
function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return(seed>>>8)%n}
const mat=(a,b)=>seq(a).map(()=>seq(b).map(()=>rnd(5)-2));
const neg=m=>m.map(r=>r.map(x=>-x));
const prod=(a,b)=>a.map(row=>seq(b[0].length).map(j=>row.reduce((s,x,i)=>s+x*b[i][j],0)));
const stack=xs=>xs.flat();
const concat=xs=>xs[0].map((_,i)=>xs.flatMap(x=>x[i]));
const trace=x=>x.reduce((s,row,i)=>s+row[i],0);
function four(A,B,C,D){return trace(prod(prod(prod(A,B),C),D));}
for(let it=0;it<450;it++){
  const q=2+rnd(4),a=1+rnd(4),b=1+rnd(4),c=1+rnd(4);
  const A=seq(q).map(()=>seq(q).map(()=>mat(a,c))), B=seq(q).map(()=>mat(c,b)),
    C=seq(q).map(()=>mat(b,c)), D=seq(q).map(()=>seq(q).map(()=>mat(c,a)));
  let source=0,split=0;
  for(let i=0;i<q;i++)for(let j=0;j<q;j++)source+=four(A[i][j],B[i],C[j],D[i][j]);
  for(let g=0;g<q;g++)split+=four(stack(A[g]),B[g],C[g],concat(D.map(x=>x[g])));
  for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)
    split+=four(concat([A[i][j],neg(A[j][i])]),stack([B[i],B[j]]),concat([C[j],C[i]]),stack([D[i][j],neg(D[j][i])]));
  if(source!==split)throw Error("signed recursion");
  recursions++;
}
function init(m,a,b){return seq(m).map(()=>seq(m).map(()=>seq(m).map(()=>mat(a,b))));}
for(let it=0;it<520;it++){
  const m=1+rnd(5),a=1+rnd(4),b=1+rnd(4),c=1+rnd(4),block=1+rnd(4);
  const A=init(m,a,c),B=init(m,c,b),C=init(m,b,c),D=init(m,c,a);
  let literal=0;
  for(let x=0;x<m;x++)for(let y=0;y<m;y++)for(let z=0;z<m;z++)for(let w=0;w<m;w++)
    literal+=four(A[x][y][z],B[x][y][w],C[x][z][w],D[y][z][w]);
  let first=0,second=0;
  for(let X=0;X<m;X+=block)for(let Y=0;Y<m;Y+=block)for(let Z=0;Z<m;Z+=block)for(let W=0;W<m;W+=block){
    const xs=seq(Math.min(m-X,block)).map(i=>X+i),ys=seq(Math.min(m-Y,block)).map(i=>Y+i),
      zs=seq(Math.min(m-Z,block)).map(i=>Z+i),ws=seq(Math.min(m-W,block)).map(i=>W+i);
    const AB=new Map(), CD=new Map(), BC=new Map(), DA=new Map();
    for(const x of xs)for(const y of ys){
      const grid=prod(stack(zs.map(z=>A[x][y][z])),concat(ws.map(w=>B[x][y][w])));
      zs.forEach((z,i)=>ws.forEach((w,j)=>AB.set([x,y,z,w].join(),grid.slice(i*a,(i+1)*a).map(r=>r.slice(j*b,(j+1)*b)))));
    }
    for(const z of zs)for(const w of ws){
      const grid=prod(stack(xs.map(x=>C[x][z][w])),concat(ys.map(y=>D[y][z][w])));
      xs.forEach((x,i)=>ys.forEach((y,j)=>CD.set([x,y,z,w].join(),grid.slice(i*b,(i+1)*b).map(r=>r.slice(j*a,(j+1)*a)))));
    }
    for(const x of xs)for(const w of ws){
      const grid=prod(stack(ys.map(y=>B[x][y][w])),concat(zs.map(z=>C[x][z][w])));
      ys.forEach((y,i)=>zs.forEach((z,j)=>BC.set([x,y,z,w].join(),grid.slice(i*c,(i+1)*c).map(r=>r.slice(j*c,(j+1)*c)))));
    }
    for(const y of ys)for(const z of zs){
      const grid=prod(stack(ws.map(w=>D[y][z][w])),concat(xs.map(x=>A[x][y][z])));
      ws.forEach((w,i)=>xs.forEach((x,j)=>DA.set([x,y,z,w].join(),grid.slice(i*c,(i+1)*c).map(r=>r.slice(j*c,(j+1)*c)))));
    }
    const pair=(L,R)=>L.reduce((s,row,i)=>s+row.reduce((t,x,j)=>t+x*R[j][i],0),0);
    for(const [k,z] of AB){first+=pair(z,CD.get(k));second+=pair(BC.get(k),DA.get(k));}
    tileOrigins++;
  }
  if(first!==literal||second!==literal)throw Error("paired tile trace");
  traceFixtures++;
}
if (2n*23n**8n<=25n**8n || (23n*64n+25n)*16n>=15n*25n*64n ||
    2n*15n**12n>=16n**12n || 46n*8n>=55n*7n)throw Error("exponent certificate");
if(recursions!==450||traceFixtures!==520||tileOrigins!==29463)throw Error('fixture coverage');
console.log({recursions,traceFixtures,tileOrigins});
