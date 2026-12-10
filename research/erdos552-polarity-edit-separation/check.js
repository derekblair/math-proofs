const assert = (ok, tag) => { if (!ok) throw Error(tag); };
let total = 0, intersections = 0, geom = 0;
for (const [q, mod] of [[4,7],[8,11]]) {
  const xy = [];
  for(let i=0;i<q;++i)for(let j=0;j<q;++j) xy.push([1,i,j]);
  for(let j=0;j<q;++j) xy.push([0,1,j]);
  xy.push([0,0,1]);
  const n=xy.length, mul=(a,b)=>{let c=0; while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&q)a^=mod;}return c;};
  const dot=(a,b)=>xy[a].reduce((s,x,i)=>s^mul(x,xy[b][i]),0);
  const lines=xy.map((_,a)=>xy.flatMap((_,b)=>dot(a,b)===0?[b]:[]));
  const omitted=new Set([0,1]), key=(a,b)=>Math.min(a,b)*n+Math.max(a,b), data=[];
  for(let x=2;x<n;++x) for(let y=x+1;y<n;++y) if(dot(x,y)!==0){
    const xs=new Set(), ys=new Set(), mids=new Set();
    for(const a of lines[x]){
      const bs=lines[y].filter(b=>dot(a,b)===0);
      assert(bs.length===1,'bijection existence');
      const b=bs[0];assert(!xs.has(a)&&!ys.has(b),'bijection injection');xs.add(a);ys.add(b);
      if(a!==b&&a!==x&&b!==y&&!omitted.has(a)&&!omitted.has(b)){
        assert(!mids.has(key(a,b)),'middle uniqueness');mids.add(key(a,b));
      }
    }
    assert(mids.size>=q-6,'literal surviving 3 paths');data.push(mids);++total;
  }
  for(let i=0;i<data.length;++i) for(let j=0;j<i;++j) {
    let c=0;for(const e of data[i])if(data[j].has(e))++c;
    assert(c<=2,'two-list overlap');++intersections;
  }
  for(let mask=1;mask<(1<<16);++mask) {
    const ids=Array.from({length:16},(_,i)=>i).filter(i=>mask>>i&1);if(ids.length<3)continue;
    const points=new Set();
    for(let i=0;i<ids.length;++i)for(let j=0;j<i;++j)
      for(const p of lines[ids[i]])if(lines[ids[j]].includes(p))points.add(p);
    assert(points.size===1||points.size>=ids.length,'line arrangement rank bound');++geom;
  }
}
console.log(JSON.stringify({total,intersections,geom}));
