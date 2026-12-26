// Run with Node.js 24 and the source directory from pinned order-17 draft #264.
// The original solver is reused with a larger actual host and explicitly scoped proper caps.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const sourceRoot = process.argv[2];
const mode = process.argv[3] ?? "base";
assert(sourceRoot);
assert(["base", "wide"].includes(mode));

const original = fs.readFileSync(path.join(sourceRoot, "anti32.js"), "utf8");
const kernel = fs.readFileSync(path.join(sourceRoot, "adaptive15.js"), "utf8");
function sha(algorithm, value) {
  return crypto.createHash(algorithm).update(value).digest("hex");
}
assert.equal(sha("sha1", "blob " + Buffer.byteLength(original) + "\0" + original), "8d7d8f5e9f193e4ac8293d7adfdf814a62a0baa3");
assert.equal(sha("sha256", kernel), "1a20332a682a84ee284f5a05069d73d277e7e89d421c3406c5d1440d8c73bf1a");

function generate(n,L,want,accept) {
 const half=Math.floor(n/2), maxSingle=Math.floor((n-1)/2);
 const R=Array.from({length:half+1},()=>[]);
 R[1]=[{kids:[],n:1,l:1,s:1,t:1}];
 function multiset(pool,left,start,kids,l,s,t,cb){
  if(!left){cb(kids,l,s,t);return}
  for(let j=start;j<pool.length;j++){
   const k=pool[j]; if(k.n>left)break; if(l+k.l>L)continue;
   kids.push(k);
   multiset(pool,left-k.n,j,kids,l+k.l,s+k.n-k.s,t+k.l-k.t,cb);
   kids.pop();
  }
 }
 for(let i=2;i<=half;i++) multiset(R.slice(1,i).flat(),i-1,0,[],0,1,0,(kids,l,s,t)=>R[i].push({kids:kids.slice(),n:i,l,s,t}));
 function make(left,right){
  const A=[];
  function walk(k,p,b){
   const j=A.length;A.push([]);
   if(p>=0){A[p].push([j,b]);A[j].push([p,-b]);}
   for(const c of k.kids)walk(c,j,-b);
  }
  walk(left,-1,1);if(right)walk(right,0,-1);accept(A);
 }
 multiset(R.slice(1,maxSingle+1).flat(),n-1,0,[],0,1,0,(kids,l,s,t)=>{if(l===L&&want(s,t))make({kids});});
 if(n%2===0)for(let i=0;i<R[half].length;i++)for(let j=0;j<=i;j++){
  const a=R[half][i],b=R[half][j];
  if(a.l+b.l===L&&want(a.s+half-b.s,a.t+b.l-b.t))make(a,b);
 }
}


const capEnd = "24,26,28,31,32,34,36]";
const directSource = original.slice(original.indexOf("function seat("), original.indexOf("const nreal=")).replaceAll("24,26,28,31]", capEnd);
const seat = new Function(directSource + "; return seat;")();
const capSource = original.split(String.fromCharCode(96))[1].replace("24,26,28,31]", capEnd);
const adaptiveSource = kernel.split("const fs=require('fs'), limit")[0]
  .replace(/function seatsRaw\(A\)\{[\s\S]*?\n\}\nfunction seats\(A\)/, capSource)
  .replace(/function seats\(A\)\{[\s\S]*?\n\}\nfunction branchJobs/, "function seats(A){return seatsRaw(A);}\nfunction branchJobs");
const verifier = new Function(adaptiveSource + "; return adaptive;")();

const models = verifier.modelSets(6);
function run(n, leaves, host, balance) {
  const result = { all: 0, direct: 0, hist: {}, checks: 0, remaining: [] };
  generate(n, leaves, balance, (tree) => {
    assert.equal(tree.length, n);
    assert.equal(tree.filter((neighbors) => neighbors.length === 1).length, leaves);
    result.all++;
    if (seat(tree) <= host) {
      result.direct++;
      return;
    }
    const row = verifier.task({A: tree, key: ""}, models, [3, 4, 5, 6], host);
    if (row.h) {
      result.hist[row.h] = (result.hist[row.h] ?? 0) + 1;
      result.checks += row.checked;
    } else {
      result.remaining.push(tree);
    }
  });
  return result;
}

const regression = run(17, 7, 32, (s, t) => t === 3 * s - 22);
assert.deepEqual(regression, {all: 1297, direct: 1090, hist: {4:190,5:9,6:8}, checks:1777, remaining:[]});
const result = run(20, 8, 38, (s, t) => t === 3 * s - 26);
assert.equal(result.all, 22416);
assert.equal(result.direct, 16415);
assert.deepEqual(result.hist, {4:4541,5:60,6:1356});
assert.equal(result.checks, 165632);
assert.equal(result.remaining.length, 44);
console.log(JSON.stringify({...result, remaining: result.remaining.length}));
if (mode === "wide") {
  for (const width of [7, 8]) {
    if (!result.remaining.length) break;
    const exactModels = verifier.modelSets(width);
    const next = [];
    let checked = 0;
    for (const tree of result.remaining) {
      const row = verifier.task({A: tree, key: ""}, exactModels, [width], 38);
      if (row.h) checked += row.checked;
      else next.push(tree);
    }
    console.log(JSON.stringify({width, closed: result.remaining.length-next.length, successfulChecks: checked, remaining: next.length}));
    result.remaining = next;
  }
}
if (result.remaining.length) console.log(JSON.stringify({unresolvedTrees: result.remaining}));
// The successful wide trajectory leaves a single analytically solved terminal.
if (mode === "wide") {
  assert.equal(result.remaining.length, 1);
  const tree = result.remaining[0];
  const heart = tree.map((neighbors, vertex) => ({neighbors, vertex})).filter((x) => x.neighbors.length > 1);
  assert.equal(heart.length, 12);
  const kept = new Set(heart.map((x) => x.vertex));
  const ends = heart.filter((x) => x.neighbors.filter(([u]) => kept.has(u)).length === 1);
  assert.equal(ends.length, 2);
  assert(ends.every((x) => x.neighbors.length === 5));
  assert(heart.every((x) => x.neighbors.length === 2 || ends.includes(x)));
  assert(tree.every((neighbors) => neighbors.every(([, sign]) => sign === neighbors[0][1])));
  assert.notEqual(ends[0].neighbors[0][1], ends[1].neighbors[0][1]);
  console.log("The double broom terminal is covered by the endpoint-swap proof in the checkpoint.");
}
