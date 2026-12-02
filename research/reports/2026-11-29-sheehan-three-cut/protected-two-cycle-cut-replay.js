// Node.js replay of the marked six-port parity and two cut lifts.

function replay() {
const ports=[0,1,2,3,4,5];
function match(ls) {
  if(!ls.length)return [[]];
  return ls.slice(1).flatMap(v=>match(ls.filter(u=>u!==ls[0]&&u!==v)).map(m=>[[ls[0],v],...m]));
}
function joins(p,q) {
  if(!p.length)return true;
  const seen=new Set([p[0][0]]);
  for(let i=0;i<6;i++)for(const [u,v] of [...p,...q])if(seen.has(u)||seen.has(v)){seen.add(u);seen.add(v);}
  return seen.size===p.length*2;
}
const caps=[0,1,2].map(k=>[0,1,2].map(i=>[i,3+((i+k)%3)]));
let tests=0,mono=0,two=0;
for(let mask=1;mask<64;mask+=2){
  const sides=[ports.filter(i=>mask>>i&1),ports.filter(i=>!(mask>>i&1))];
  for(const a of match(sides[0]))for(const b of match(sides[1]))for(const mark of [0,1]){
    let weight=0;
    let expected=0;
    for(const cap of caps){
      if(cap.some(([u,v])=>(mask>>u&1)!==(mask>>v&1)))continue;
      const p=cap.filter(([u])=>mask>>u&1);
      const q=cap.filter(([u])=>!(mask>>u&1));
      if(!joins(a,p)||!joins(b,q))continue;
      const k=(mark?q:p).length;
      weight^=k%2;
      if(p.length===1&&mark===0 || q.length===1&&mark===1)expected=1;
    }
    const first=sides[0].filter(i=>i<3).length;
    const last=sides[0].filter(i=>i>=3).length;
    if(first===3&&last===3)mono++; else two++;
    if(weight!==expected)throw Error("incorrect rooted coefficient");
    tests++;
  }
}
if(tests!==120||mono!==30)throw Error("unexpected abstract case count");
const allEdges=(cycles)=>cycles.flatMap(c=>c.map((v,i)=>[v,c[(i+1)%c.length]]));
const key=(a,b)=>Math.min(a,b)+"-"+Math.max(a,b);
function witness(V,E,first,second) {
   const path=[first], seen=new Set(path);
   function dfs(t){
     if(path.length===V.length)return t===second?path.slice():null;
     for(const [a,b] of E){
       const v=a===t?b:b===t?a:null;
       if(v===null||seen.has(v)||(v===second&&path.length+1!==V.length))continue;
       path.push(v);seen.add(v);
       const w=dfs(v);
       if(w)return w;
       path.pop();seen.delete(v);
     }
     return null;
   }
   return dfs(first);
}
const example=(n,blue,vertices,u,v,outside)=>{
  const V=Array.from({length:n},(_,i)=>i);
  const red=allEdges([V]);
  const rest=allEdges(blue);
  const all=new Set([...red,...rest].map(([x,y])=>key(x,y)));
  if(all.size!==2*n||blue.flat().length!==n||new Set(blue.flat()).size!==n)throw Error("not a simple quartic fixture");
  const mask=new Set(vertices);
  const edgeSet=rest.filter(([a,b])=>mask.has(a)&&mask.has(b)).concat(red.filter(([a,b])=>mask.has(a)&&mask.has(b)));
  const plant=vertices.map(i=>i);
  if(plant[0]!==u||plant.at(-1)!==v)throw Error("bad shore order");
  const alternative=witness(vertices,edgeSet,u,v);
  if(!alternative||!alternative.some((x,i)=>i&&key(alternative[i-1],x)!==key(plant[i-1],plant[i])))throw Error("no distinct path");
  const expanded=alternative.concat(outside);
  if(new Set(expanded).size!==n||expanded.length!==n||allEdges([expanded]).some(([a,b])=>!all.has(key(a,b))))throw Error("lift failed");
  let twoCuts=0;
  for(let l=1;l<n;l++)for(let s=0;s<n;s++){
    const inside=i=>(i-s+n)%n<l;
    const count=rest.filter(([a,b])=>inside(a)!==inside(b)).length;
    if(!count)twoCuts++;
  }
  return {n,blue,alternative,expanded,twoCuts:twoCuts/2};
};
const p=example(12,[[0,2,4],[1,3,5],[6,8,10],[7,9,11]],[0,1,2,3,4,5],0,5,[6,7,8,9,10,11]);
const q=example(19,[[0,2,5,8,11,15],[1,4,7,3,6],[9,12,16,18],[10,13,17,14]],[0,1,2,3,4,5,6,7,8],0,8,[9,10,11,12,13,14,15,16,17,18]);
if(p.twoCuts!==1||q.twoCuts!==0)throw Error("unexpected cut counts");
return {tests,monochromatic:mono,otherStates:two,p,q};
}

console.log(JSON.stringify(replay()));
