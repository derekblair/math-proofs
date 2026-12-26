import assert from 'node:assert/strict';
const X=[0,1,2,3,4,5,6,7], bit=(l,u)=>((l&u).toString(2).replaceAll('0','').length&1);
const masks=Array.from({length:256},(_,x)=>x), set=m=>X.filter(x=>(m>>x)&1);
let frames=0,signs=0,graphs=0;
for(const m of masks){
 const T=set(m);if(T.length!==4)continue;
 const h=T.reduce((a,b)=>a^b,0);if(!h)continue; // exactly the affine tetrahedra
 const sum=new Set(T.flatMap(x=>T.map(y=>x^y)));
 assert.equal(sum.size,7);assert(!sum.has(h));
 const forms=X.filter(l=>bit(l,h)).map(l=>{
  const wt=T.reduce((a,u)=>a+bit(l,u),0);
  assert(wt===1||wt===3);
  const twist=+(wt===1);
  return {l,twist};
 });
 assert.equal(forms.length,4);
 const bad=(j,u)=>forms.filter(({l,twist})=>(bit(l,u)^((j&1)*twist))===0).length;
 for(const u of T)assert.equal(bad(3,u),1);
 for(const u of X)assert.equal(bad(4,u),u===0?4:u===h?0:2);
 for(const {l,twist} of forms){
  assert.equal(Array.from({length:64},(_,x)=>x).filter(x=>(bit(l,x&7)^((x>>3&1)*twist))===0).length,32);
  signs++;
 }
 frames++;
}
assert.equal(frames,56);assert.equal(signs,224);
const plus=(x,y)=>(((x>>3)+(y>>3))&7)*8+((x^y)&7);
const put=(j,v)=>8*j+v;
const T=[0,1,2,4], h=7;
for(const mb of masks)for(const me of masks){
 if((mb&~23)||(me&1))continue; // b supported in T, e avoids zero.
 const b=set(mb),e=set(me);
 const allowed=new Set([h,put(2,h),put(6,h),
 ...T.flatMap(u=>[put(3,u),put(5,u)]),...b.flatMap(u=>[put(1,u),put(7,u)]),
 ...e.map(u=>put(4,u))]);
 const S=[...allowed];
 if(S.some(x=>S.some(y=>allowed.has(plus(x,y)))))continue;
 let sum=0;
 for(const l of X.filter(l=>bit(l,h))){
  const twist=+(T.filter(u=>bit(l,u)).length===1);
  const f=x=>bit(l,x&7)^((x>>3&1)*twist);
  const ehalf=Array.from({length:64},(_,x)=>x).reduce((z,x)=>z+(!f(x)?S.filter(s=>!f(plus(x,s))).length:0),0)/2;
  sum+=ehalf;
 }
 const E_h=+(e.includes(h));
 assert.equal(sum,32*(b.length+T.length+e.length-E_h));
 graphs++;
}
// b>7/75, d-b>1931/5000, b<29/250, and e<=1/2.
assert(7*5000+1931*75>479*75*5);
assert(390-3*116/2===216); // s>.216, so min(a,c)>.091.
assert(32*(2*479+91-1000)>1000);
assert(116+500+500<2*640);
console.log(JSON.stringify({frames,signs,graphs}));
