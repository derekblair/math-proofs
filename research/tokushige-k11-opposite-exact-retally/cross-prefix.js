const neg=i=>((3-Math.floor(i/3))%3)*3 + ((3-i%3)%3);

const sign=i=>[0,Math.floor(i/3),i%3];
const I=[0,1,2,3,4,5,6,7,8];
const leftovers=sel=>I.filter(i=>!sel.includes(i));
function bounds(ids,offs,signs,norm){
 return [0,1,2].map(r=>{let d=[norm,norm,norm];
  ids.forEach((i,j)=>{let s=sign(i)[r];d[(offs[j]+3-s)%3]+=signs[j];});
  return [Math.min(...d),Math.max(...d)];
 });
}
function residues(ids,mod,fn){
 for(let w=0;w<3**ids.length;w++){
  const r=Array(9).fill(0);
  ids.forEach((i,j)=>r[i]=Math.floor(w/3**j)%3);
  const t=r.reduce((a,b)=>a+b,0);if(t%3===mod)fn(r,(t-mod)/3);
 }
}
function check(r,h,u,v){
 let L=u.map(([lo,hi],i)=>h-i-lo-v[i][0]),U=u.map(([lo,hi],i)=>h+i+1-hi-v[i][1]);
 return search(r,L,U);
}
const strictExceptions=new Set([60,180,488,828,900,1476,1548,1620,2432,2674,4376,4618,4860,6594,6618,13128,13152,13176]);
function pairC(i,j){return bounds([i,j],[0,0],[1,-1],0);}

function antiVectors(a,b,c,d){
 const O=[];
 for(let p=0;p<3;p++){
  const v=Array(9).fill(0),q=(3-p)%3;
  for(let r=0;r<3;r++){
   v[3*r+(p+3-sign(a)[r])%3]++;
   v[3*r+(p+3-sign(b)[r])%3]--;
   v[3*r+(q+3-sign(c)[r])%3]++;
   v[3*r+(q+3-sign(d)[r])%3]--;
  }
  O.push(v);
 }
 return O;
}
function antiBest(r,h,A,need=3){
 const ids=r.map((x,i)=>i).filter(i=>r[i]),R=Array(9).fill(0);
 const M=ids.map(i=>[0,1,2].map(p=>sign(i).flatMap((v,j)=>Array.from({length:r[i]},(_,k)=>j*3+(p+k+3-v)%3))));
 let best=0;
 function rec(i){
  if(i===ids.length){
   if(R.slice(0,3).some(x=>x<h||x>h+1))return;
   for(const rows of A)best=Math.max(best,rows.filter(row=>row.every((x,j)=>x+R[j]>=h-Math.floor(j/3)&&x+R[j]<=h+1+Math.floor(j/3))).length);
   return;
  }
  for(const m of M[i]){
   for(const j of m)R[j]++;
   if(R.slice(0,3).every(x=>x<=h+1))rec(i+1);
   for(const j of m)R[j]--;
   if(best===need)return;
  }
 }
 rec(0);return best;
}


const pm=[];for(let m=1;m<512;m++){let n=m.toString(2).replace(/0/g,'').length;if(n>=4&&n<=8)pm.push(m);}
function orbit(m){let a=[];for(let p=0;p<3;p++)for(let q=0;q<3;q++){let n=0;for(let i=0;i<9;i++)if(m>>i&1)n|=1<<(3*((Math.floor(i/3)+p)%3)+(i%3+q)%3);a.push(n);}return [...new Set(a)];}
const reps=new Map();for(let m of pm){let o=orbit(m);if(m===Math.min(...o))reps.set(m,o);}
const pop=Array.from({length:512},(_,m)=>m.toString(2).replace(/0/g,'').length);
const inc=Array.from({length:512},(_,m)=>m);const hist={};
function all(a,b,c,d,r,h){ 
 const rows=[];for(let p=0;p<3;p++)for(let q=0;q<3;q++){ const v=Array(9).fill(0);for(let j=0;j<3;j++){v[3*j+(p+3-sign(a)[j])%3]++;v[3*j+(p+3-sign(b)[j])%3]--;v[3*j+(q+3-sign(c)[j])%3]++;v[3*j+(q+3-sign(d)[j])%3]--;}rows.push(v);}
 const ids=r.map((x,i)=>i).filter(i=>r[i]),R=Array(9).fill(0);
 const M=ids.map(i=>[0,1,2].map(p=>sign(i).flatMap((v,j)=>Array.from({length:r[i]},(_,k)=>j*3+(p+k+3-v)%3))));
 const masks = new Set();
 function rec(i){if(i===ids.length){if(R.slice(0,3).some(x=>x<h||x>h+1))return;let m=0;rows.forEach((row,b)=>{if(row.every((x,j)=>x+R[j]>=h-Math.floor(j/3)&&x+R[j]<=h+1+Math.floor(j/3)))m|=1<<b;});masks.add(m);return;}
 for(const m of M[i]){for(const j of m)R[j]++;if(R.slice(0,3).every(x=>x<=h+1))rec(i+1);for(const j of m)R[j]--;}
 }
 rec(0);return [...masks].filter(m=>![...masks].some(x=>m!==x&&(m&x)===m));
}
const map=new Map();let total=0;const crossExceptions=[];
for(const a of I)if(a!==0&&a<neg(a))for(const b of I)if(b!==0&&b!==a)for(const c of I)if(c>0&&c!==b&&c!==a){
 residues(leftovers([0,a,b,c]),1,(r,t)=>{
 let ms=all(0,b,a,c,r,t);++total;const robust=m=>orbit(m).some(o=>ms.some(p=>(p&o)===o));if(!robust(79)){crossExceptions.push(`0${b}${a}${c}:`+r.reduce((z,x,i)=>z+x*3**i,0));if(!robust(103)||!robust(107))throw Error('cross+fork');}let key=ms.sort((a,b)=>a-b).join(',');map.set(key,(map.get(key)||0)+1);
 });}
for(const [k,n] of map){const ms=k.split(',').map(Number);if(!ms.length)throw Error();let best=Math.max(...ms.map(m=>pop[m]));(hist.product??=Array(10).fill(0))[best]+=n;for(const [u,oo] of reps){let z=Math.max(...oo.map(o=>Math.max(...ms.map(m=>pop[m&o]))));(hist[u]??=Array(10).fill(0))[z]+=n;}}
const expected="0518:828,0715:828,0813:828,0815:828,0738:1548,0542:6594,0542:6618,0746:6594,0746:6618,0756:6618,0857:828";
if(crossExceptions.join(",")!==expected)throw Error("keys");
const P=[0,0,0,0,0,40,3934,3820,118,5696];
for(const m of [15,57,75,77])if(hist[m][4]!==13608)throw Error("line-plus-seat");
if(total!==13608||map.size!==116||JSON.stringify(hist.product)!==JSON.stringify(P)||hist[79][5]!==13597||hist[79][4]!==11||hist[123][6]!==13161||hist[123][5]!==447)throw Error("census");
console.log(JSON.stringify({total,distinct:map.size,hist,crossExceptions}));
