
"use strict";
const assert=require("node:assert/strict");
const modes=[];
const U={11:20,12:22,13:24,14:26,15:28};
function mode(b,i,name,pOut=1,vIn=0,vOut=0,oMin=i-1,inExtra=0){
 modes.push({b,i,name,pOut,vIn,vOut,oMin,inExtra,C:U[b]+i+vIn+inExtra});
}
for(const [b,i] of [[11,5],[12,4],[13,3],[14,2],[15,1]])mode(b,i,'none');
for(const [b,i] of [[12,3],[13,2],[14,1]]){
 mode(b,i,'p+',2);if(b===14)mode(14,2,'v- (via depth 2)');else mode(b,i,'v-',1,1);mode(b,i,'v+',1,0,1);
 for(let j=1;j<i;j++)for(const sign of ['+','-'])mode(b,i,'int'+j+sign,1,0,0,i===3?4:2,1);
}
const at=['p+','v-','v+'];
for(let j=0;j<3;j++)for(let k=j;k<3;k++){
 const m=[j,k];mode(13,1,at[j]+' '+at[k],1+m.filter(x=>x===0).length,m.filter(x=>x===1).length,m.filter(x=>x===2).length);
}
for(let j=0;j<3;j++)for(const sign of ['+','-']){
 mode(13,1,'B2'+at[j]+sign,1+2*(j===0),2*(j===1),2*(j===2));
}
function allocation(w,m,x,q,o,s){
 for(let qi=0;qi<=Math.min(11,q);qi++)for(let xo=0;xo<=Math.min(w.pOut,x-q);xo++){
  if(qi+xo+s<=x && 11-qi<=m-1-o && w.oMin+w.pOut-xo<=o && w.C+11-qi+w.pOut-xo<=m)
   return true;
 }return false;
}
const overflow=[];for(let b=1;b<16;b++)for(let i=1;b+i<=16;i++){
  const c=(b<=2?0:b-2)+Math.ceil(i/2);
  if(c>11)overflow.push([b,i,c,16-b-i]);
}
assert.deepEqual(overflow,[[11,5,12,0],[12,3,12,1],[12,4,12,0],[13,1,12,2],[13,2,12,1],[13,3,13,0],[14,1,13,1],[14,2,13,0],[15,1,14,0]]);
assert.equal(modes.length,32);
let boundary=0, extreme=0, protectedRows=0, qLimited=0, middles=0, large=0, cover=0, minGap=Infinity,minLimited=Infinity,minBoundary=Infinity;
for(const w of modes)for(let Q=55-Math.max(0,2*w.vOut-1);Q<=55;Q++){
 let lower=Math.ceil((Q-1)/2);
 for(let m=lower;m<Q;m++){
  let x=Q-1-m,s=Math.min(x,w.vOut);
  let k= w.C+11-m;
  if(w.b===15&&m<=29){
   assert.equal(Q,55);
   const t=m===27?1:m===28?2:3;
   const E=m-1-(2*(15-t)-2);
   const K=Math.floor((Q*m-Q*(Q-1)/2)/(m-15));
   assert(E>=0&&K<=2*(E+1-t));
   assert(m>Math.floor((Q*m-Q*(Q-1)/2)/(m-25)));
   assert(Q-1-m>15&&26-15>=11);
   protectedRows++;continue;
  }
  if(w.b===14&&w.i===2&&m===27){
   assert.equal(Q,55);assert(m-2>=24&&27>15&&27-14>=11&&27-14-2>=1);
   protectedRows++;continue;
  }
  if(m===w.C){
   let lim=w.pOut+s;
   let cap=x-lim;
   assert(lim>=1&&cap>=11);
   if(m===28){
    assert.equal(Q,55);assert.equal(x,26);assert.equal(lim,1);
    const count=Math.ceil((x*(x+1)/2-m*10)/(x-10));
    assert.equal(count,5);assert.equal(2*(m-x)+1,5);
    assert(x*(x+1)/2>m*10+2*(x-10));
    extreme++;
   }else{
    assert.equal(m,27);assert(Q===54||Q===55);
    const upper=m*10+(2*(m-cap-1)+1)*(x-10);
    const gap=x*(x+1)/2-upper;
    assert(gap>0);minBoundary=Math.min(minBoundary,gap);
   }
   for(let q=11;q<=cap;q++)for(let o=Math.max(q-1,w.oMin);o<m;o++){
    assert(allocation(w,m,x,q,o,s));cover++;
   }
   boundary++;continue;
  }
  assert(m>w.C);
  if(k>0){
   let gap=x*(x+1)/2-m*(k-1)-(11-k)*(12-k)/2-Math.max(0,2*w.oMin-1)*Math.max(0,w.oMin+1-k);
   assert(gap>0);middles++;minGap=Math.min(minGap,gap);
   let cap=x;
   if(m-w.C<w.pOut){
    assert(m>=x);const margin=gap-(2*(m-x)+1)*(x-k+1);
    assert(margin>0);minLimited=Math.min(minLimited,margin);qLimited++;cap--;
   }
   for(let q=k;q<=cap;q++)for(let o=Math.max(q-1,w.oMin);o<m&&m-1-o+q>=11;o++){
    assert(allocation(w,m,x,q,o,s),JSON.stringify({w,Q,m,q,o,s}));
    cover++;
   }
  }else{
   assert(21+Math.max(0,2*(w.pOut+w.oMin)-1)<m);large++;
   for(let q=0;q<=x;q++)for(let o=Math.max(q-1,w.pOut+w.oMin);o<m&&m-1-o>=11;o++){
    assert(allocation(w,m,x,q,o,s),JSON.stringify({w,Q,m,q,o,s}));
    cover++;
   }
  }
 }
}
console.log(JSON.stringify({overflow,classes:modes.length,cover,boundary,extreme,protectedRows,qLimited,middles,large,minGap,minLimited,minBoundary}));
console.log('D18-N29-DIRECT-OVERFLOW-ARITHMETIC-PASS');
