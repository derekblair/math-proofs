// Exact dense-affine-fiber core counting: input rows [denom,constant,coefficients].
function countCore(rows,n){
  let H=new Set(),added=[];
  for(;;){
    const r=rows.find(r=>r.a.filter((v,i)=>v!==0&&!H.has(i)).length>=2);
    if(!r)break;
    let before=H.size;r.a.forEach((v,i)=>{if(v!==0)H.add(i)});added.push(H.size-before);
  }
  const h=[...H],rest=Array.from({length:n},(_,i)=>i).filter(i=>!H.has(i));
  let count=0n;
  for(let mask=0;mask<2**h.length;mask++){
    let allowed=Array(n).fill(3),ok=true;
    for(let r of rows){
      let c=r.c;for(let j=0;j<h.length;j++)if(mask>>j&1)c+=r.a[h[j]];
      let supp=rest.filter(i=>r.a[i]!==0);
      if(supp.length>1)throw Error("not unary");
      const valid=x=>x===0||x===r.den;
      if(!supp.length){if(!valid(c)){ok=false;break}}
      else{let i=supp[0],a=r.a[i];allowed[i]&=(valid(c)?1:0)|(valid(c+a)?2:0);if(!allowed[i]){ok=false;break}}
    }
    if(ok){let ways=1n;for(let i of rest)ways*=BigInt(allowed[i]===3?2:1);count+=ways}
  }
  return{count,core:H.size,added};
}
function brute(rows,n){
  let c=0n;
  for(let s=0;s<2**n;s++)if(rows.every(r=>{let v=r.c;for(let i=0;i<n;i++)if(s>>i&1)v+=r.a[i];return v===0||v===r.den}))c++;
  return c;
}
let seed=4312;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
let fixtures=0,positive=0,assignments=0,core=0;
for(let t=0;t<1200;t++){
  const n=1+Math.floor(rnd()*12),m=Math.floor(rnd()*12),rows=[];
  for(let j=0;j<m;j++){
    const den=1+Math.floor(rnd()*3),c=Math.floor(rnd()*7)-3,
      a=Array.from({length:n},()=>rnd()<.65?0:Math.floor(rnd()*7)-3);
    rows.push({den,c,a});
  }
  const {count,core:h,added}=countCore(rows,n),b=brute(rows,n);
  if(count!==b)throw Error("count disagreement");
  if(count){
    positive++;const total=1n<<BigInt(n);
    if(2n*BigInt(h)*count*count>9n*total*total)throw Error("core bound");
    if(count*4n**BigInt(added.length)>total*3n**BigInt(added.length))throw Error("product bound");
  }
  fixtures++;assignments+=2**n;core+=h;
}
console.log({fixtures,positive,assignments,core,status:"PASS"});
