const id=[0,1,2,3];
const mul=(a,b)=>a.map(x=>b[x]);
const key=p=>p.join("");
const inv=p=>id.map(x=>p.indexOf(x));
const all=[];
for(const a of id)for(const b of id)for(const c of id)for(const d of id){
 const p=[a,b,c,d];if(new Set(p).size===4)all.push(p);
}
function subgroup(gens){
 const out=[id], seen=new Set([key(id)]);
 for (const v of out) for(const g of gens) {
  const p=mul(v,g),k=key(p);
  if(!seen.has(k)){out.push(p);seen.add(k);}
 }
 return out;
}
function orbitDecomposition(H,a,b){
 const reps=[], coset=new Map();
 for(const g of all) if(!coset.has(key(g))) {
  const i=reps.length;
  reps.push(g);
  for(const h of H)coset.set(key(mul(h,g)),i);
 }
 const perms=[id,a,b].map(p=>reps.map(g=>coset.get(key(mul(g,p)))));
 return {coset,perms,reps};
}
function order(a){let g=a,i=1;while(key(g)!==key(id)){g=mul(g,a);i++;}return i;}
const normal=subgroup([[1,0,3,2],[2,3,0,1]]);
const a=[1,2,3,0], h=[1,0,2,3], H=subgroup([h]);

const b=[1,3,0,2], large = orbitDecomposition(H,a,b);
const small = orbitDecomposition(subgroup([h,...normal]),a,b);
if (subgroup([a,b]).length !== 24 || normal.length !== 4) throw Error("wrong group");
for (const v of normal) for (const g of all) {
 if (!normal.some(z => key(z) === key(mul(mul(g,v),inv(g))))) throw Error("non-normal fiber");
}
if (large.perms[0].some((_,i) => new Set(large.perms.map(p=>p[i])).size !== 3)) {
 throw Error("upstairs should be simple");
}
if (large.reps.length !== 12 || small.reps.length !== 3) throw Error("wrong coset census");
const v = 4;
const base = small.coset.get(key(large.reps[v]));
if (small.perms[0][base] !== small.perms[2][base]) throw Error("no projected parallel pair");
const cycle = [];
let x = v;
do {
 const y = large.perms[0][x];
 cycle.push(x,12+y);
 x = large.perms[2].indexOf(y);
} while (x !== v && cycle.length <= 24);
if (x !== v || cycle.length !== 8 || new Set(cycle).size !== 8) throw Error("bad lift");
console.log({ a,b,upstairsVertices:24,quotientVertices:6,lapPeriod:4,cycle });
