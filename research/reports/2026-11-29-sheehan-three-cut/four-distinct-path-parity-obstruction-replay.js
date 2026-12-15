// Run with Node.js. The certificate uses arbitrary abstract shore states.
function replay() {
const labels = Array.from({length:10},(_,i)=>i);
const groups = [[0,1,2],[3,4],[5,6],[7,8,9]];
const matchings = list => list.length ? list.slice(1).flatMap(b=>matchings(list.filter(a=>a!==list[0]&&a!==b)).map(m=>[[list[0],b],...m])) : [[]];
const capings = matchings(labels);
const lookup = new Map(capings.map((m,i)=>[JSON.stringify(m),i]));
const cover = new Map();
const nbits = a => a.reduce((m,x)=>m|(1<<x),0);
const connected = (a,b) => {
  if (!a.length) return true;
  const seen = new Set([a[0][0]]);
  for (let i=0;i<a.length+b.length;i++)
    for (const [u,v] of [...a,...b]) if(seen.has(u)||seen.has(v)){seen.add(u);seen.add(v)}
  return seen.size===2*a.length;
};
for (let t=0;t<8;t++) for(let s=0;s<1024;s++) {
  const red = Array.from({length:3},(_,i)=>t>>i&1);
  const roster = groups.map(g=>g.filter(i=>s>>i&1));
  if(roster.some((g,i)=>g.length+(red[i-1]??0)+(red[i]??0)!==2))continue;
  const p=[];let ends=[];
  for(let i=0;i<4;i++){
    ends.push(...roster[i]);
    if(!red[i]) { if(ends.length!==2)throw Error("bad cover");p.push(ends);ends=[] }
  }
  if(!cover.has(s))cover.set(s,[]);
  cover.get(s).push(p);
}
const family = Array.from({length:1024},(_,mask)=>matchings(labels.filter(i=>mask>>i&1)));
const gluing = family.map(m=>m.map(p=>m.filter(q=>connected(p,q))));
const signature = (mask, p, q) => {
  let row=0n;
  for(const mp of gluing[mask][p]) for(const mq of gluing[1023^mask][q]) {
    const c=[...mp,...mq].sort((x,y)=>x[0]-y[0]);
    const i=lookup.get(JSON.stringify(c));
    const color=mask>>c[0][0]&1;
    let value=1;
    for(let j=1;j<5;j++)if((mask>>c[j][0]&1)===color)value|=1<<j;
    row^=BigInt(value)<<BigInt(5*i);
  }
  return row;
};
const pivot = a => a.toString(2).length-1;
const bad=[];
const basis = Array(4725);
let total=0,rank=0;
for(let mask=1;mask<1024;mask+=2) {
  const op=mask^1023;
  for(let p=0;p<family[mask].length;p++) for(let q=0;q<family[op].length;q++) {
    total++;
    if((cover.get(mask)??[]).some(c=>connected(family[mask][p],c)) || (cover.get(op)??[]).some(c=>connected(family[op][q],c))) continue;
    const id=bad.push([mask,p,q])-1;
    let row=signature(mask,p,q), combination=1n<<BigInt(id);
    while(row){
      const k=pivot(row);
      if(!basis[k]){basis[k]=[row,combination];rank++;break}
      row^=basis[k][0];combination^=basis[k][1];
    }
  }
}
const plantMask=513;
const blueIndex=family[510].findIndex(m=>JSON.stringify(m)==="[[1,2],[3,4],[5,6],[7,8]]");
const plant=signature(plantMask,0,blueIndex);
let row=plant, combination=0n;
while(row && basis[pivot(row)]){
  const [r,c]=basis[pivot(row)];row^=r;combination^=c;
}
if(row)throw Error("plant outside span");
const certificate=[];
for(let i=0;i<bad.length;i++)if(combination>>BigInt(i)&1n)certificate.push(bad[i]);
let xor=plant;
for(const s of certificate)xor^=signature(...s);
if(xor)throw Error("certificate mismatch");
return {total,forbidden:bad.length,rank,certificate,plantSupport:[...plant.toString(2)].filter(x=>x==="1").length};

}
const result = replay();
if (result.total !== 15120 || result.forbidden !== 11439 || result.rank !== 1372 || result.certificate.length !== 408 || result.plantSupport !== 48) throw new Error("unexpected census");
console.log(JSON.stringify(result));
