function cartier(a,active,p,mod=p){
a=a.map(BigInt);let q=a.length,Q=new Map([['0'.repeat(q),1]]);function mul(A,B){let C=new Map;for(let [x,u]of A)for(let [y,v]of B){let z=[...x].map((b,i)=>String.fromCharCode(b.charCodeAt(0)+y.charCodeAt(i)-48)).join('');C.set(z,((C.get(z)||0)+u*v)%mod)}return new Map([...C].filter(([x,v])=>v));}
for(let M of active){let L=new Map([['0'.repeat(q),1]]);for(let i=0;i<q;i++)if(M>>i&1)L.set('0'.repeat(i)+'1'+'0'.repeat(q-i-1),mod-1);Q=mul(Q,L)}
let h=mod/p,R=new Map([['0'.repeat(q),1]]),P=R;for(let i=1;i<=(p-1)*h;i++){R=mul(R,Q);if(i===h-1)P=R;}
while(a.some(x=>x)){let N=new Map;for(let [x,v] of mul(P,R)){let y='';for(let i=0;i<q;i++){let k=x.charCodeAt(i)-48;if(k%p!=Number(a[i]%BigInt(p)))break;y+=String.fromCharCode(48+Math.floor(k/p));}if(y.length===q)N.set(y,v);}P=N;a=a.map(x=>x/BigInt(p));}
return P.get('0'.repeat(q))||0;
}
function solve(a,pred,p,mod=p){let q=a.length,ans=0,F=(b,f,ls)=>{if(f===(1<<q)-1){ans=(ans+cartier(a.map(x=>BigInt(x)>2n?BigInt(x)-2n:0n),ls,p,mod))%mod;return;}
  if(b!==f)ls=[...ls,b^f];
  for(let i=0;i<q;i++){let t=1<<i;if(f&t)continue;if(b&t){F(b,f|t,ls);continue;}if((pred[i]&f)!==pred[i])continue;F(b|t,BigInt(a[i])===1n?f|t:f,ls);}
};F(0,0,[]);return ans;}
function brute(a,pred){let c=a.map(()=>0),F=()=>{let s=0,d=true;for(let i=0;i<a.length;i++)if(c[i]<a[i]){d=false;if(c.every((x,j)=>!(pred[i]>>j&1)||x===a[j])){c[i]++;s+=F();c[i]--;}}return d?1:s;};return F()}
let seed=10972,rand=(n)=>(((seed=Math.imul(1664525,seed)+1013904223)|0)>>>8)%n;
let checks=0;
for(let q=1;q<=4;q++)for(let z=0;z<40;z++){let pred=Array.from({length:q},(_,i)=>rand(1<<i)),a=Array.from({length:q},()=>1+rand(4)),b=brute(a,pred);for(let [p,m]of [[2,2],[3,3],[2,4]]){if(b%m!==solve(a,pred,p,m))throw [a,pred,p,m,b];checks++;}}
console.log(checks,'exact checks');

const large=10n**100n+729n;
for(const [p,m] of [[2,2],[3,3],[2,4]]){
 for(let b of [1n,2n,3n]){
  let W=1n;for(let i=1n;i<=b;i++) W=W*(large+i)/i;
  if(solve([large,b],[0,0],p,m)!==Number(W%BigInt(m)))throw 'huge parallel';
 }
 if(solve([large,large-1n],[0,1],p,m)!==1)throw 'huge series';
}
console.log('12 additional exact binary-size controls');
