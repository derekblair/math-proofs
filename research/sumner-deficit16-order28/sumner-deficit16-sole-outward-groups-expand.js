// Expand only the signed rooted types belonging to rejected grouped profiles.
function soleWords(records,receive){
 const root=[[],[{word:"()",leaf:1}]];
 function forest(order,pool,first,items,visit){
  if(!order){visit(items);return;}
  for(let j=first;j<pool.length;j++){
   const x=pool[j];if(x.b>order)break;
   items.push(x);
   forest(order-x.b,pool,j,items,visit);
   items.pop();
  }
 }
 for(let n=2;n<=9;n++){
  const pool=root.flatMap((bin,b)=>bin.flatMap(x=>[{b,word:"+"+x.word,leaf:x.leaf},{b,word:"-"+x.word,leaf:x.leaf}]));
  const options=[];
  forest(n-1,pool,0,[],s=>options.push({word:"("+s.map(x=>x.word).sort().join("")+")",leaf:s.reduce((a,x)=>a+x.leaf,0)}));
  if(options.length!==[0,1,2,7,26,107,458,2058,9498,44947][n]||new Set(options.map(x=>x.word)).size!==options.length)throw Error("Signed rooted inventory");
  root.push(options);
 }
 const negativePool=root.flatMap((bin,b)=>bin.map(x=>({b,word:"-"+x.word,leaf:x.leaf})));
 const memoNeg=new Map(),memo=new Map();
 function negative(n,leaf){
  if(n>9)throw Error("Need a larger leaf-attached negative catalogue");
  const k=n+","+leaf;
  if(!memoNeg.has(k)){
   const results=[];
   forest(n,negativePool,0,[],xs=>{
    if(xs.reduce((a,x)=>a+x.leaf,0)===leaf)results.push(xs.map(x=>x.word));
   });
   memoNeg.set(k,results);
  }
  return memoNeg.get(k);
 }
 function legacy(b,l){
  const U=[0,1,2,4,6,8,10,15,17,19,20,22,23,24,26];
  let u=U[b];
  if(b>=3){
   if(l===2)u=b+Number([3,5,7].includes(b));
   else{
    u=Math.min(u,Math.ceil((3*(b+l)-4)/2),4*b-2*l-4);
    if(l===3&&b>=5)u=Math.min(u,b+1);
    if(l>=b-2)u=Math.min(u,2*b-2);
   }
  }
  return u-b;
 }
 function variants(B){
  if(memo.has(B.id))return memo.get(B.id);
  if(B.b===1){memo.set(B.id,["()"]);return ["()"];}
  const n=B.b-1-B.pos.reduce((a,x)=>a+x.b,0),leaf=B.l-B.pos.reduce((a,x)=>a+x.l,0);
  const minus=negative(n,leaf).filter(s=>legacy(B.b,B.l+Number(s.length+B.pos.length===1))===B.d);
  const pos=[];
  for(const x of B.pos){
   const z=pos.at(-1);
   if(z?.node.id===x.id)z.count++;else pos.push({node:x,count:1});
  }
  const words=[];
  function plus(j,stash){
   if(j===pos.length){
    for(const W of minus)words.push("("+[...stash,...W].sort().join("")+")");
    return;
   }
   const {node,count}=pos[j],bins=variants(node);
   function choose(k,i){
    if(!k){plus(j+1,stash);return;}
    for(let z=i;z<bins.length;z++){
     stash.push("+"+bins[z]);choose(k-1,z);stash.pop();
    }
   }
   choose(count,0);
  }
  plus(0,[]);
  if(words.length!==B.c||new Set(words).size!==words.length)throw Error("Literal grouped count at "+B.id+" got "+words.length+" expected "+B.c);
  memo.set(B.id,words);
  return words;
 }
 const joined=new Set();
 for(const {forest,count} of records)if(forest.length===1&&forest[0].b===14){
  const W=variants(forest[0]);
  if(W.length!==count)throw Error("Sole forest multiplicity");
  for(const word of W){
   if(joined.has(word))throw Error("Repeated signed branch word");
   joined.add(word);receive(word);
  }
 }
 return {joined:joined.size,cachedTypes:memo.size};
}