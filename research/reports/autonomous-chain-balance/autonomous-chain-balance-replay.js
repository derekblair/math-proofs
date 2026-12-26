const cseq=(r,n,f)=>{const a=[];function go(x){if(a.length===r){f(a);return}for(let y=x;y<=n;y++){a.push(y);go(y);a.pop()}}go(0)};
let fixtures=0,brackets=0,checks=0,maxExtensionCount=0;
for (let d=0;d<4;d++)for(let u=0;u<4;u++)for(let r=1;r<=4;r++)for(const k of [6,8,10,13,17,22]){
 const trials=[];cseq(r,d,a=>trials.push(a.slice()));const tails=[];cseq(r,u,b=>tails.push(b.slice()));
 for(const a of trials)for(const b of tails){
  const cc=Array.from({length:r},()=>Array(k+1).fill(0)),v=[];
  let tot=0;
  function go(min){const j=v.length;if(j===r){tot++;v.forEach((g,i)=>cc[i][Math.max(0,Math.min(k,g-d))]++);return}
   for(let g=Math.max(a[j],min);g<=d+k+b[j];g++){v.push(g);go(g);v.pop()}}
  go(0);fixtures++; maxExtensionCount=Math.max(maxExtensionCount,tot);
  const L=cc.reduce((s,x)=>s+x[0]+x[1],0),R=cc.reduce((s,x)=>s+x[k-1]+x[k],0);
  if((L+R)*(d+k+u+1)>tot*r*(d+u+4))throw Error('combined tail');
  const cmp=3*(d+u+4)<=2*(d+k+u+1);
  if(cmp){
   brackets++;
   if(!cc.some(x=>(3*(x[0]+x[1]+x[k-1]+x[k])<=2*tot)))throw Error('core bracket');
   if(!cc.some(x=>{let z=0;return x.slice(0,k).some(y=>{z+=y;return 3*Math.min(z,tot-z)>=tot})}))throw Error('balanced pair');
  }
  for(const x of cc)for(let i=2;i<=k-2;i++){
   if(243*x[i]>80*tot)throw Error('separator atom');checks++;
  }
 }
}
console.log(JSON.stringify({fixtures,brackets,checks,maxExtensionCount}));