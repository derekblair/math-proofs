const nreal=17, rooted=[[],[[]]];
for(let n=2;n<=17;n++){
 const pool=rooted.flatMap((z,b)=>z.map(t=>[b,t]));const P=[];
 function f(r,j,z){if(!r){P.push(z);return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;f(r-b,i,z.concat([w]));}
 }
 f(n-1,0,[]);rooted[n]=P;
}
function skels(n){
 const R=new Map();
 for(const t of rooted[n]){
  const A=[];function walk(t,p){const v=A.length;A.push([]);if(p>=0){A[p].push(v);A[v].push(p);}for(const s of t)walk(s,v);}
  walk(t,-1);
  function key(u,p){return "("+A[u].filter(w=>w!==p).map(w=>key(w,u)).sort().join("")+")";}
  const code=A.map((_,u)=>key(u,-1)).sort()[0];
  R.set(code,A);
 }
 return [...R.values()];
}


const A=skels(17);if(A.length!==48629)throw Error('skeleton inventory');
const fs=require('fs'),out={};for(let L=2;L<=16;L++)out[L]=fs.openSync('SK'+L+'.tmp','w');
for(const T of A){
 const L=T.filter(W=>W.length===1).length;
 const E=T.flatMap((W,u)=>W.filter(v=>u<v).map(v=>[u,v]));
 if(E.length!==16)throw Error('tree');
 fs.writeSync(out[L],E.flat().join(' ')+'\n');
}

for(let L=2;L<=16;L++){fs.closeSync(out[L]);fs.renameSync('SK'+L+'.tmp','SK'+L+'.txt');}
