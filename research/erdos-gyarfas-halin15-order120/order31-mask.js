const printResult = value => console.log(JSON.stringify(value));
const label=[[0,1,3],[0,2,3],[1,2,5]], P=[4,8,16];
const pow=x=>x>=4&&(x&(x-1))===0;
function allowed(i,j,d){const m=i===0||j===0?3:5;for(let a=m;a<=14;a++)if(pow(a+d+2))return false;return true;}
const good=[];
for(let a of P)for(let b of P)for(let c of P){
 const v=[a,b,c];if(label.every(([i,j])=>allowed(i,j,v[i]+v[j]-2)))good.push(v);
}
if(JSON.stringify(good)!==JSON.stringify([[8,8,8],[16,16,16]]))throw good;
const L={8:[],16:[]};
for(let q of [8,16])for(let d=2;d<=30;d+=2)if(allowed(0,1,d+q))L[q].push(d);
let tests=[];
for(let a of [8,16])for(let b of [8,16]){
 const R=[];
 for(let x of L[a])for(let y of L[b])if(P.includes(x+y))R.push([x,y]);
 if(R.length) {
  const [u,v]=R[0];
  const badA=R.every(([x])=>x===u)&&!allowed(0,1,2+2*u);
  const badB=R.every(([,y])=>y===v)&&!allowed(0,1,2+2*v);
  if(!badA&&!badB)throw {a,b,R};
 }
 tests.push({a,b,R});
}
printResult({good,L,tests});