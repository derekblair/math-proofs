function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}
function count(m,l) {
  let sum=0n;
  for (let j=0;j<m;j++) sum+=((1n<<BigInt(gcd(m,j)))-1n)**BigInt(l-1);
  if (sum%BigInt(m)) throw Error("Burnside sum");
  return sum/BigInt(m);
}
const m=18, size=1<<m, polynomial=0x40027;
function mul(a,b) {
  let c=0;
  while (b) {
    if (b&1) c^=a;
    b>>=1;
    a<<=1;
    if (a&size) a^=polynomial;
  }
  return c;
}
for (let d=1; d<=m/2; d++) for (let f=1<<d; f<2<<d; f++) {
  let r=polynomial;
  for (let i=m;i>=d;i--) if (r&(1<<i)) r^=f<<(i-d);
  if (!r) throw Error("reducible modulus");
}
function linearMap(fn) {
  const table=new Uint32Array(size);
  for (let i=0; i<m; i++) {
    const base=1<<i, image=fn(base);
    for (let j=0;j<base;j++) table[base+j]=image^table[j];
  }
  return table;
}
const sq=linearMap(x=>mul(x,x));
function trace(x,d) {
  let s=0;
  for (let i=0;i<m;i+=d) {
    s^=x;
    for (let j=0;j<d;j++) x=sq[x];
  }
  return s;
}
const tr2=linearMap(x=>trace(x,2)), tr6=linearMap(x=>trace(x,6));
const visited=new Uint8Array(size), subfield=[];
let orbits=0;
for (let x=0;x<size;x++) {
  if (sq[sq[x]]===x) subfield.push(x);
  if (!x || visited[x]) continue;
  orbits++;
  let y=x;
  do { visited[y]=1; y=sq[y]; } while (y!==x);
}
if (subfield.length!==4 || BigInt(orbits)!==count(m,2)) throw Error("orbit control");
let restrictions=0;
for (const coefficient of [1,2,13,467,size-1]) {
  const fs=linearMap(x=>tr6[x]^tr2[mul(coefficient,x)]);
  function star(x,y) {
    return mul(x,y)^sq[mul(x,fs[y])^mul(y,fs[x])];
  }
  for (const x of subfield) for (const y of subfield) {
    if (star(x,y)!==mul(x,y)) throw Error("subfield product");
    restrictions++;
  }
  for (const slope of [1,3,173]) {
    const seen=new Uint8Array(size);
    for (let x=0;x<size;x++) {
      const y=star(slope,x);
      if (seen[y]) throw Error("division map");
      seen[y]=1;
    }
  }
}
console.log(JSON.stringify({orbits,restrictions,divisionMaps:15,algebraicL4Count:String(count(162,4))}));
