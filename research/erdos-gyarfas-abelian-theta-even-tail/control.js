
const assert=(v)=>{if(!v)throw Error("assert")}
const gcd=(p,q)=>q?gcd(q,p%q):p;
function wire(r,s,k,a,b,c){
 const h=s-k+1;
 let x=0,y=0; const W=[[x,y]], dir=[];
 const move=(dx,dy,n=1)=>{while(n--){x+=dx;y+=dy;W.push([x,y]);dir.push(dx+dy)}};
 move(1,0,r);move(0,1,h);
 for(let u=0;u<k-1;u++){move(-1,0);move(0,-1);move(-1,0);move(0,1)}
 move(-1,0,r-2*(k-1));move(0,-1,h);
 assert(x===0&&y===0);
 W.pop();assert(new Set(W.map(String)).size===W.length);
 const V=[], E=[];
 for(let i=0;i<W.length;i++){
  const j=(i+1)%W.length, n=(i+W.length-1)%W.length;
  const [x,y]=W[i],[xx,yy]=W[j];
  // incoming is V on positive, U on negative; outgoing the reverse.
  const p=dir[n]===1?1:0,q=dir[i]===1?0:1;
  const key=(l)=>[x,y,l].join(",");
  V.push(key(p));
  if(p!==q){V.push(key(q));E.push(a)}
  E.push(x===xx?c:b);
 }
 assert(new Set(V).size===V.length&&E.length===V.length);
 assert(E.reduce((x,y)=>x+y,0)===2*(r*(a+b)+s*(a+c)-k*a));
 return [W.length,E.length];
}
let t=0,l=0,f=0;
for(let k=1;k<=8;k++)for(let r=2*k-1;r<=2*k+4;r++)for(let s=k+1;s<=k+6;s++){
 wire(r,s,k,1,5,5);t++;
}
for(let a=1;a<=15;a++)for(let b=1;b<=15;b++)for(let c=1;c<=15;c++){
 const g=gcd(a,gcd(b,c)), A=(a+b)/g,B=(a+c)/g,d=gcd(A,B),al=a/g;
 const A0=A/d,B0=B/d,r0=2*d-1,s0=d+1;
 const end=A*r0+B*s0+d*(A0-1)*(B0-1);
 for(let m=end;m<end+30;m++){
  let k=1;while((m+k*al)%d)k++;assert(k<=d);
  let r=r0;while(r<=r0+B0 && (m+k*al-r*A)%B)r++;
  const s=(m+k*al-r*A)/B;assert(Number.isInteger(s)&&s>=s0);
  l++;if (m===end){wire(r,s,k,a,b,c);f++;}
 }
}
// Independently enumerate weighted simple cycles in collapsed rank-one family.
for(let m=1;m<=20;m++){
 const e=[];for(let i=0;i<m;i++){
  e.push([2*i,2*i+1,1]);
  for(let j=0;j<2;j++)e.push([2*i,2*((i+1)%m)+1,5]);
 }
 const E=Array.from({length:2*m},()=>[]);
 e.forEach(([i,j,L],k)=>{E[i].push([j,L,k]);E[j].push([i,L,k]);});
 const out=new Set();
 function dfs(s,u,M,n,last,L){
  for(const[v,w,i]of E[u]){
   if(v===s&&n>=1&&i!==last){out.add(L+w);continue}
   if(v>s&&!(M&(1n<<BigInt(v))))dfs(s,v,M|(1n<<BigInt(v)),n+1,i,L+w)
  }
 }
 if(m<=10){ for(let s=0;s<2*m;s++)dfs(s,s,1n<<BigInt(s),0,-1,0);
 assert(out.size===2&&out.has(10)&&out.has(6*m)); }
}
console.log({notchedCoordinates:t,thresholdSolutions:l,thresholdLiteralWeightedLifts:f,rankOneLiteralCycleCases:10});
