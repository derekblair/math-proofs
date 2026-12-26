function gamma(a){const d=new Uint8Array(1<<a.length);for(let mask=d.length-1;mask>=0;mask--)for(const b of a)if((b|mask)!==mask)d[mask]=Math.max(d[mask],1+d[mask|b]);return d[0]}
function mkg(a,es){const z=a.slice();for(const [u,v] of es){z[u]|=1<<v;z[v]|=1<<u}return z}
const ok=x=>{if(!x)throw Error('check failed')};
const F8=g=>(g+2)*(g+4), cycle=(a,path)=>mkg(a,path.map((v,i)=>[v,path[(i+1)%path.length]]));
const c4free=a=>!a.some((x,i)=>a.slice(0,i).some(y=>{const z=x&y;return !!(z&(z-1))}));
const min2=a=>a.every(x=>!!(x&(x-1)));
let hosts=0,tri=0,even=0,tail=0;
for(let n=3;n<=6;n++){
 const E=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)E.push([u,v]);
 for(let mask=0;mask<1<<E.length;mask++){
  const a=mkg(Array(n).fill(0),E.filter((_,i)=>mask>>i&1));if(!min2(a)||!c4free(a))continue;
  hosts++;
  for(let v=0;v<n;v++){const b=mkg([...a,0,0],[[v,n],[v,n+1],[n,n+1]]);ok(8*b.length<=F8(gamma(b)));tri++}
 }
}
const K3=cycle([0,0,0],[0,1,2]),K3with6=cycle([...K3,0,0,0,0,0],[0,3,4,5,6,7]);ok(gamma(K3with6)===6);even++;
for(const m of [3,5,6,7,8])for(let ell=0;ell<=2;ell++){
 const n=3+m+ell, path=[0,...Array.from({length:ell},(_,i)=>3+i),3+ell], positions=Array.from({length:m},(_,i)=>3+ell+i);
 const a=cycle(mkg([...K3,...Array(n-3).fill(0)],path.slice(1).map((v,i)=>[path[i],v])),positions);
 ok(c4free(a)&&min2(a));ok(gamma(a)>=gamma(K3)+m+ell-(m%2?1:2));ok(8*n<=F8(gamma(a)));tail++;
}
const sharp=[258,293,10,148,40,82,160,328,131];ok(min2(sharp)&&c4free(sharp));const t=cycle([...sharp,0,0],[2,9,10]);ok(gamma(sharp)===8&&gamma(t)===9);
console.log(JSON.stringify({hosts,tri,even,tail,sharp:[8,9]}));
