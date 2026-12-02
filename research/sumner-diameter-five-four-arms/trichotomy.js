// Run with Node.js.
const result = (function () {

let seed = 7322191;
function random() {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed / 4294967296;
}
const stats = {queue: 0, same: 0, dominant: 0, high: 0, low: 0};
const require = (ok, detail) => { if (!ok) throw Error(detail); };
for (let a = 1; a <= 25; a++) for (let b = 1; b <= 25; b++)
for (let c = 1; c <= 25; c++) for (let d = 1; d <= 25; d++) {
  const size = [a,b,c,d], F = a+b+c+d;
  const largest = Math.max(...size), index = size.indexOf(largest);
  const otherSign = i => i % 2 ? a+c : b+d;
  if (2*largest > F+1) {
    require(2*largest-3 >= otherSign(index), "large individual");
    stats.same++;
    continue;
  }
  const pair = [[0,2],[0,3],[1,2],[1,3]].find(([i,j]) => size[i]+size[j]+Math.min(size[i],size[j]) > F);
  if (!pair) { stats.queue++; continue; }
  const [i,j] = pair;
  if (i % 2 === j % 2) {
    require(2*Math.max(size[i],size[j])-3 >= otherSign(i), "same sign pair");
    stats.same++;
  } else {
    require(F-size[i]-size[j] <= 2*Math.min(size[i],size[j])-3, "dominant pair");
    stats.dominant++;
  }
}
for (let test = 0; test < 4000; test++) {
  const x1 = 1 + Math.floor(random()*8), x2 = 1 + Math.floor(random()*8);
  const X = x1+x2, y1 = Math.ceil((X+3)/2)+Math.floor(random()*7);
  const y2 = 1+Math.floor(random()*y1), F = X+y1+y2, n = F+6, m = 2*n-2;
  const bias = test%3===0 ? 0.86 : test%3===1 ? 0.58 : 0.5;
  const V = Array.from({length:m}, (_,i)=>i);
  const edges = V.map(()=>Array(m).fill(false));
  for (const i of V) for (let j=i+1;j<m;j++) {
    edges[i][j] = random() < bias; edges[j][i] = !edges[i][j];
  }
  const out = edges.map(row=>row.filter(Boolean).length);
  const p = out.indexOf(Math.max(...out)), min = Math.min(...out);
  if (out[p]>=Math.max(n-1,2*(n-y1-1)-2)
      || m-1-min>=Math.max(n-1,2*(n-Math.max(x1,x2)-1)-2)) {
    stats.high++; continue;
  }
  stats.low++;
  const b = V.find(v=>v!==p && out[v]>=n-2);
  require(b!==undefined, "second root");
  const c = V.find(u=>u!==b && edges[p][u] && V.some(v=>v!==p && edges[b][v] && edges[u][v]));
  require(c!==undefined, "first center");
  const d = V.find(v=>v!==p && edges[b][v] && edges[c][v]);
  const used = new Set([p,b,c,d]);
  function pick(anchor, outward) {
    const v = V.find(w=>!used.has(w) && (outward ? edges[anchor][w] : edges[w][anchor]));
    require(v!==undefined, "seat");
    used.add(v);
    return v;
  }
  const s1=pick(c,true), s2=pick(d,true);
  for (let k=0;k<x1;k++) pick(s1,false);
  for (let k=0;k<x2;k++) pick(s2,false);
  for (let k=0;k<(test%2 ? y1 : y2);k++) pick(b,true);
  for (let k=0;k<(test%2 ? y2 : y1);k++) pick(p,true);
  require(used.size===n,"injective placement");
}
return stats;
})();
console.log(JSON.stringify(result));
