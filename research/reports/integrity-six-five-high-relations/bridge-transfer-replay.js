function verifyBridgeTransfer() {
  const assert = (ok, label) => { if (!ok) throw Error(label); };
  function transitive(p) {
    return p.every((mask, j) => p.slice(0,j).every((req,i) =>
      !(mask & (1<<i)) || (mask & req) === req));
  }
  function extensions(p, vertices) {
    const out = [];
    const full = vertices.reduce((x,v)=>x|(1<<v),0);
    function visit(mask, seq) {
      if (mask === full) { out.push(seq); return; }
      for (const i of vertices) {
        const b = 1 << i;
        if (!(mask&b) && !(p[i]&full&~mask)) visit(mask|b, [...seq,i]);
      }
    }
    visit(0,[]);
    return out;
  }
  function components(vertices, edges, ignored) {
    const remaining = new Set(vertices);
    const all = [];
    for (const v of vertices) {
      if (!remaining.delete(v)) continue;
      const comp = [v];
      for (const a of comp) {
        for (const [i,[s,t]] of edges.entries()) {
          if (ignored.has(i)) continue;
          const b = a===s?t:a===t?s:-1;
          if (remaining.delete(b)) comp.push(b);
        }
      }
      all.push(comp.sort((a,b)=>a-b));
    }
    return all;
  }
  let total=0, connected=0, split=0, extSum=0, jointChecks=0, shared=0, simultaneous=0;
  let negative, positive;
  function check(p, checkAll = true) {
    const vertices = p.map((_,i)=>i);
    const edges = vertices.flatMap(b=>vertices.filter(a=>a<b && !(p[b]&(1<<a))).map(a=>[a,b]));
    if (components(vertices,edges,new Set()).length!==1) return;
    connected++;
    const bridges = new Set(edges.flatMap((_,i)=> {
      const groups=components(vertices,edges,new Set([i]));
      return groups.length===2 && groups.every(g=>g.length>=2)?[i]:[];
    }));
    if (!bridges.size) return;
    split++;
    const blocks = components(vertices,edges,bridges);
    const blockId = new Map(blocks.flatMap((b,i)=>b.map(v=>[v,i])));
    const rank = (a,b) => a<b && Boolean(p[b]&(1<<a));
    const incoming = new Map(), outgoing = new Map();
    for (const i of bridges) {
      let [a,b]=edges[i];
      const [left,right] = components(vertices,edges,new Set([i]));
      const leftAnchor=left.find(v=>v!==a&&v!==b), rightAnchor=right.find(v=>v!==a&&v!==b);
      const leftFirst=rank(leftAnchor,rightAnchor);
      const aInLeft=left.includes(a);
      if (leftFirst !== aInLeft) [a,b]=[b,a];
      const u=blockId.get(a), v=blockId.get(b);
      assert(!incoming.has(v) && !outgoing.has(u), "path degree");
      incoming.set(v,{u,a,b});
      outgoing.set(u,{v,a,b});
    }
    const starts = blocks.map((_,i)=>i).filter(i=>!incoming.has(i));
    assert(starts.length===1,"unique start");
    const order=[];
    for (let i=starts[0];i!==undefined;i=outgoing.get(i)?.v) order.push(i);
    assert(order.length===blocks.length,"path order");
    const orderIndex = new Map(order.map((b,i)=>[b,i]));
    const cutEdge = new Map(order.slice(0,-1).map((i,j)=>{
      const {a,b}=outgoing.get(i);
      return [a<b?a+":"+b:b+":"+a,{j,forward:a<b}];
    }));
    const locals=order.map(i=>extensions(p,blocks[i]));
    const literal=extensions(p,vertices);
    extSum+=literal.length;
    const swaps=[...bridges].map(i=>edges[i]);
    function compute(conditions) {
      const chosen=conditions.map(([a,b])=>({a,b,same:blockId.get(a)===blockId.get(b),cross:cutEdge.get(Math.min(a,b)+":"+Math.max(a,b))}));
      let row=[1,0];
      order.forEach((block,i)=>{
        const first=incoming.get(block)?.b, last=outgoing.get(block)?.a;
        const local=chosen.filter(q=>q.same&&blockId.get(q.a)===block);
        const next=[0,0];
        for (const word of locals[i]) {
          if (!local.every(q=>word.indexOf(q.a)<word.indexOf(q.b))) continue;
          for(let l=0;l<=1;l++) for(let r=0;r<=1;r++) {
            if (l && word[0]!==first || r && word.at(-1)!==last) continue;
            if (l && r && first===last) continue;
            if (chosen.some(q=>q.cross?.j===i && (r===1)===(q.a<q.b?q.cross.forward:!q.cross.forward))) continue;
            next[r]+=row[l];
          }
        }
        row=next;
      });
      return row[0];
    }
    function verify(conditions) {
      const count=literal.filter(seq=>conditions.every(([a,b])=>seq.indexOf(a)<seq.indexOf(b))).length;
      assert(count===compute(conditions),"count mismatch "+JSON.stringify({p,conditions,count}));
      jointChecks++;
      return count;
    }
    verify([]);
    const oriented=edges.flatMap(([a,b])=>[[a,b],[b,a]]);
    oriented.forEach(e=>verify([e]));
    if (checkAll) for(const e of oriented) for(const f of oriented) verify([e,f]);
    for (const block of order) {
      const l=incoming.get(block),r=outgoing.get(block);
      if (!l || !r) continue;
      const n=verify([[l.b,l.a],[r.b,r.a]]);
      if (l.b===r.a) {
        assert(n===0,"shared port simultaneously used");
        shared++;
      } else if(n>0) simultaneous++;
    }
  }
  function visit(p,n) {
    if(p.length===n) { total++; check(p); return; }
    for(let m=0;m<(1<<p.length);m++){
      const q=[...p,m];
      if(transitive(q)) visit(q,n);
    }
  }
  for(let n=1;n<=7;n++) visit([],n);
  const summary={total,connected,split,extSum,jointChecks,shared,simultaneous};
  const fixture=[3,3,3].flatMap((k,j)=>Array(k).fill((1<<(k*j))-1));
  fixture[3]&=~(1<<2);
  fixture[6]&=~(1<<5);
  assert(transitive(fixture),"fixture poset");
  check(fixture);
  return {summary, fixture, withFixture:{jointChecks,shared,simultaneous,extSum}};
}

console.log(JSON.stringify(verifyBridgeTransfer(), null, 2));
