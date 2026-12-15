const paths=[
 [[0,1],[2,3,4,5,6,7]], [[0,3,4,5,1],[2,6,7]],
 [[0,3,4,6,5,1],[2,7]], [[0,3,1],[2,6,5,4,7]],
 [[0,5,4,3,1],[2,6,7]], [[0,5,6,4,3,1],[2,7]],
 [[0,5,1],[2,3,4,6,7]]];
const edges=[[0,1],[2,3],[3,4],[4,5],[5,6],[6,7],[0,3],[1,3],[1,5],[0,5],[2,6],[4,6],[4,7],[2,7]];
const key=(a,b)=>a<b?a+":"+b:b+":"+a,kset=new Set(edges.map(([a,b])=>key(a,b)));
let states=paths.map((p,i)=>{
  if(new Set(p.flat()).size!==8||p.flat().length!==8||p[0][0]!==0||p[0].at(-1)!==1||p[1][0]!==2||p[1].at(-1)!==7)throw Error("roster");
  let R=p.flatMap(w=>w.slice(1).map((b,i)=>[w[i],b])),rs=new Set(R.map(([a,b])=>key(a,b)));
  if(R.some(([a,b])=>!kset.has(key(a,b))))throw Error("red edge");
  let B=edges.filter(([a,b])=>!rs.has(key(a,b))),out=[];
  for(let s=0;s<256;s++){
    let on=v=>s>>v&1,good=0;
    for(let v=0;v<8;v++)if(!on(v)&&B.some(([a,b])=>a===v&&on(b)||b===v&&on(a)))good|=1<<v;
    if(R.every(([a,b])=>(!on(a)||(good>>b&1))&&(!on(b)||(good>>a&1)))){
      let pc=[0,1,2,7].filter(on).length;if(s&&pc<(i===0?3:1))throw Error("local ports");out.push({s,good});
    }
  }
  return out;
});
let seed=4221;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
function perm(n){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[p[i],p[j]]=[p[j],p[i]]}return p}
let graphs=0,checkedCycles=0,checkedStates=0,minPacking=999;
for(let fixture=0;fixture<22;fixture++){
  let explicit=fixture>=18,n=explicit?5*(fixture-17):fixture+5;
  let c0=Array.from({length:n},(_,i)=>i),c1;for(let t=0;t<100000;t++){let p=perm(n);if(p.every((a,i)=>{let b=p[(i+1)%n];return Math.abs(a-b)!==1&&Math.abs(a-b)!==n-1})){c1=p;break}}
  if(!c1)throw Error("no base");
  let base=explicit?c0.flatMap(a=>[[a,(a+1)%n],[a,(a+2)%n]]):[c0,c1].flatMap(c=>c.map((a,i)=>[a,c[(i+1)%n]])),adj=Array.from({length:n},()=>[]);
  base.forEach(([a,b],e)=>{adj[a].push([b,e]);adj[b].push([a,e])});
  // Greedy distance-two packing.
  let pack=[],blocked=new Set();
  for(let v=0;v<n;v++)if(!blocked.has(v)){pack.push(v);blocked.add(v);for(let [u] of adj[v]){blocked.add(u);for(let [w] of adj[u])blocked.add(w)}}
  if(17*pack.length<n||explicit&&5*pack.length!==n)throw Error("packing bound");minPacking=Math.min(minPacking,pack.length);
  // Euler circuit and port wiring.
  let used=new Set(),stack=[0],tour=[];
  while(stack.length){let v=stack.at(-1),z=adj[v].find(([,e])=>!used.has(e));if(z){used.add(z[1]);stack.push(z[0])}else tour.push(stack.pop())}
  tour.reverse();tour.pop();let visits=Array(n).fill(0),seg=tour.map(v=>[v,visits[v]++]),seams=[];
  let linked=Array.from({length:n},()=>[]);
  for(let i=0;i<seg.length;i++){let [v,j]=seg[i],[w,k]=seg[(i+1)%seg.length],a=j?7:1,b=k?2:0;seams.push([8*v+a,8*w+b]);linked[v].push([a,w,b]);linked[w].push([b,v,a])}
  let total=7**pack.length,signatures=new Set(),reps=explicit?total:Math.min(total,300);
  for(let idx=0;idx<reps;idx++){
    let variant=Array(n).fill(0),t=idx;for(let v of pack){variant[v]=t%7;t=Math.floor(t/7)}
    let w=seg.flatMap(([v,j])=>paths[variant[v]][j].map(x=>8*v+x)),E=new Set([...seams,...Array.from({length:n},(_,i)=>edges.map(([a,b])=>[8*i+a,8*i+b])).flat()].map(([a,b])=>key(a,b)));
    let es=w.map((a,i)=>key(a,w[(i+1)%w.length]));
    if(new Set(w).size!==8*n||es.some(x=>!E.has(x)))throw Error("invalid Hamilton");
    let signature=es.sort().join("|");if(signatures.has(signature))throw Error("duplicate");signatures.add(signature);
    // Independently search true seam-compatible local states, with all-zero as sole solution.
    let assigned=Array(n).fill(null);
    function compat(v,x){for(let [a,u,b] of linked[v])if(assigned[u]){let y=assigned[u];if((x.s>>a&1)&&!(y.good>>b&1)||(y.s>>b&1)&&!(x.good>>a&1))return false}return true}
    function rec(nonzero){
      let v=-1,opts=null;
      for(let i=0;i<n;i++)if(!assigned[i]){
        let o=states[variant[i]].filter(x=>compat(i,x));
        if(!o.length)return false;
        if(v<0||o.length<opts.length){v=i;opts=o}
      }
      if(v<0)return nonzero;
      for(let x of opts){assigned[v]=x;checkedStates++;if(rec(nonzero||!!x.s))return true;assigned[v]=null}
      return false;
    }
    if(rec(false))throw Error("weak witness");checkedCycles++;
  }
  graphs++;
}
console.log({localStates:states.map(x=>x.length),graphs,checkedCycles,checkedStates,minPacking,status:"PASS"});
