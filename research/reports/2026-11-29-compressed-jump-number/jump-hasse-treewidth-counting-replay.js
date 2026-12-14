"use strict";
const assert = require("node:assert/strict");
const put = (m,r,ins,outs,opt,count,poly) => {
  const key = [r.join(","),ins,outs].join("/");
  const x = m.get(key);
  if (!x) { m.set(key,{r,ins,outs,opt,count,poly:poly.slice()}); return; }
  if (opt > x.opt) { x.opt=opt; x.count=count; }
  else if (opt === x.opt) x.count+=count;
  for (let i=0;i<poly.length;i++) x.poly[i]=(x.poly[i]||0n)+poly[i];
};
const flag = (i) => 1n<<BigInt(i);
const signs = (poly,n) => n<0 ? poly.map(x=>-x) : poly;
const out = (rows,fn) => { const next=new Map(); for (const s of rows.values()) fn(next,s); return next; };
let auditedStates=0;
function evaluate(T,H,unweightedVertices) {
  function go(a){
    const r=build(a);
    for(const s of r.rows.values()){
      assert(s.count!==0n);
      assert.equal(s.poly.length-1,s.opt);
      assert.equal(s.poly.at(-1),s.count);
      assert(s.poly.every(x=>x===0n || ((x>0n)===(s.count>0n))));
      auditedStates++;
    }
    return r;
  }
  function build(a){
    if (a.kind==="leaf") return {bag:[],rows:new Map([["/0/0",{r:[],ins:0n,outs:0n,opt:0,count:1n,poly:[1n]}]])};
    const {bag,rows}=go(a.child);
    if (a.kind==="add") {
      assert(!bag.includes(a.v));
      return {bag:[...bag,a.v],rows:out(rows,(m,s)=>{
        const k=s.r.length?Math.max(...s.r)+1:0;
        for(let c=0;c<k;c++) put(m,[...s.r,c],s.ins,s.outs,s.opt,s.count,s.poly);
        for(let c=0;c<=k;c++) put(m,[...s.r.map(j=>j+(j>=c)),c],s.ins,s.outs,s.opt,s.count,s.poly);
      })};
    }
    if (a.kind==="del") {
      const i=bag.indexOf(a.v);assert(i>=0);
      return {bag:bag.filter((_,j)=>i!==j),rows:out(rows,(m,s)=>{
        const c=s.r[i], v=s.r.filter((_,j)=>j!==i), last=!v.includes(c);
        const drop=(z)=> (z& (flag(i)-1n)) | ((z>>1n)&~(flag(i)-1n));
        const f=last?-1n:1n;
        put(m,last?v.map(j=>j-(j>c)):v,drop(s.ins),drop(s.outs),s.opt,f*s.count,signs(s.poly,Number(f)));
      })};
    }
    if (a.kind==="arc") {
      const [u,v]=H[a.edge],i=bag.indexOf(u),j=bag.indexOf(v);assert(i>=0&&j>=0);
      return {bag,rows:out(rows,(m,s)=>{
        if(s.r[i]<s.r[j]) put(m,s.r,s.ins,s.outs,s.opt,s.count,s.poly);
        if(s.r[i]===s.r[j]&&!(s.outs&flag(i))&&!(s.ins&flag(j)))
          put(m,s.r,s.ins|flag(j),s.outs|flag(i),s.opt+1,-s.count,[0n,...signs(s.poly,-1)]);
      })};
    }
    if (a.kind==="join"){
      const b=go(a.right);assert.deepEqual(bag,b.bag);
      const groups=new Map();
      for(const s of b.rows.values()){const k=s.r.join(",");if(!groups.has(k))groups.set(k,[]);groups.get(k).push(s);}
      return {bag,rows:out(rows,(m,s)=>{
        for(const t of groups.get(s.r.join(","))||[])if(!(s.ins&t.ins)&&!(s.outs&t.outs)){
          const conv=Array(s.poly.length+t.poly.length-1).fill(0n);
          for(let i=0;i<s.poly.length;i++)for(let j=0;j<t.poly.length;j++)conv[i+j]+=s.poly[i]*t.poly[j];
          put(m,s.r,s.ins|t.ins,s.outs|t.outs,s.opt+t.opt,s.count*t.count,conv);
        }
      })};
    }
    throw Error("bad node");
  }
  const {bag,rows}=go(T);assert.deepEqual(bag,[]);assert.equal(rows.size,1);
  const {opt,count,poly}=rows.values().next().value,sgn=unweightedVertices%2?-1:1;
  return {opt,count:BigInt(sgn)*count,poly:signs(poly,sgn)};
}
function decompose(n,H,separator,left) {
  const linear=(verts,edges,keep)=>{
    let tree={kind:"leaf"};
    for(const v of verts)tree={kind:"add",v,child:tree};
    for(const edge of edges)tree={kind:"arc",edge,child:tree};
    for(const v of verts.slice(keep.length).reverse())tree={kind:"del",v,child:tree};
    return tree;
  };
  const V=Array.from({length:n},(_,i)=>i);
  if(!separator)return linear(V,H.map((_,i)=>i),[]);
  const C=new Set(separator),L=new Set(left),right=V.filter(x=>!C.has(x)&&!L.has(x));
  const RR=new Set(right), le=[],re=[],sh=[];
  H.forEach(([u,v],i)=>{
    const l=L.has(u)||L.has(v),r=RR.has(u)||RR.has(v);assert(!(l&&r));
    (l?le:r?re:sh).push(i);
  });
  let t={kind:"join",child:linear([...separator,...left],le,separator),
    right:linear([...separator,...right],re,separator)};
  for(const edge of sh)t={kind:"arc",edge,child:t};
  for(const v of separator.slice().reverse())t={kind:"del",v,child:t};
  return t;
}
function close(n,arc){
  const r=Array.from({length:n},()=>Array(n).fill(false));
  for(const [u,v] of arc)r[u][v]=true;
  for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)r[i][j] ||= r[i][k]&&r[k][j];
  return r.flatMap((R,u)=>R.flatMap((a,v)=>a&&!R.some((b,w)=>b&&r[w][v])?[[u,v]]:[]));
}
function brute(n,H) {
  const V=Array.from({length:n},(_,i)=>i), seen=new Set(), a=[];
  function visit(mask,S) {
    if(a.length===n){for(let t=S;;t=(t-1n)&S){seen.add(t);if(t===0n)break;}return;}
    for(const v of V) if(!(mask&flag(v))&&!H.some(([x,y])=>y===v&&!(mask&flag(x)))){
      const i=a.length?H.findIndex(([x,y])=>x===a[a.length-1]&&y===v):-1;
      a.push(v);visit(mask|flag(v),S|(i<0?0n:flag(i)));a.pop();
    }
  }
  visit(0n,0n);const poly=[];
  for(let s of seen){let k=0;for(;s;s&=s-1n)k++;poly[k]=(poly[k]||0n)+1n;}
  return {opt:poly.length-1,count:poly.at(-1),poly};
}
// Independent full-extension brute force; counts exact optimum extensions,
 // not selected subsets. Used to replay the height-two parsimonious reduction.
function extensionOptimum(n,H) {
  const V=Array.from({length:n},(_,i)=>i), pred=Array(n).fill(0),next=Array(n).fill(0);
  for(const [u,v] of H) {pred[v]|=1<<u;next[u]|=1<<v;}
  let opt=-1,count=0n,all=0n;
  function visit(mask,last,k) {
    if(mask===(1<<n)-1){all++;if(k>opt){opt=k; count=1n;}else if(k===opt)count++;return;}
    for(const v of V)if(!(mask>>v&1)&&!(pred[v]&~mask))visit(mask|1<<v,v,k+(last<0?0:next[last]>>v&1));
  }
  visit(0,-1,0);
  return {opt,count,all};
}
function replayHardness(n,H) {
  const source=extensionOptimum(n,H);
  const arcs=Array.from({length:n},(_,v)=>[v,n+v]).concat(H.map(([u,v])=>[u,n+v]));
  const target=extensionOptimum(2*n,arcs);
  assert.equal(target.opt,n);assert.equal(target.count,source.all);
}
function replay(){
  let rng=0x149ffa83, cases=0, joins=0, reductions=0;
  const rnd=()=>{rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0;};
  function check(n,H,separator,left) {
    const expected=brute(n,H),tested=evaluate(decompose(n,H,separator,left),H,n);
    assert.deepEqual(tested,expected,{n,H,separator,left});cases++;joins+=+!!separator;
  }
  for(let n=0;n<=5;n++) {
    const V=Array.from({length:n},(_,i)=>i),pairs=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    const tested=new Set();
    for(let j=0;j<1<<pairs.length;j++) {
      const h=close(n,pairs.filter((_,i)=>j>>i&1)), key=JSON.stringify(h);
      if(tested.has(key))continue; tested.add(key);
      check(n,h);
      if(n<=4||(n===5&&reductions<76)){replayHardness(n,h);reductions++;}
      const pair=pairs.find(([u,v])=>!h.some(([x,y])=>u===x&&v===y));
      if(pair)check(n,h,V.filter(v=>!pair.includes(v)),[pair[0]]);
    }
  }
  for(let j=0;j<250;j++){
    const n=5+(rnd()%4),V=Array.from({length:n},(_,i)=>i),side=V.map(()=>rnd()%4);
    const C=V.filter(i=>side[i]===0),L=V.filter(i=>side[i]===1),a=[];
    for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)
      if((!side[u]||!side[v]||(side[u]===1)===(side[v]===1))&&rnd()%3===0)a.push([u,v]);
    check(n,close(n,a),C,L);
  }
  console.log(JSON.stringify({cases,joins,reductions,auditedStates}));
}
if(require.main===module)replay();
module.exports={evaluate,decompose};
