const assert=(p,m)=>{if(!p)throw Error(m)};
function check(n,F){
 const N=(1<<n),all=N-1;let masks=0;
 const allowed=(i,j,A,g)=>((A>>i)&1)||((A>>j)&1)||g[i]===g[j];
 function feasible(A){
  const g=Array(n);let k=0;const s=31-Math.clz32(A);
  for(let z=1;z<=n;z++){let i=(s+z)%n;if(A>>i&1)k++;else g[i]=k;}
  for(const c of F){
   let ok=false;for(let last=0;last<2;last++){
    if(last&&!allowed(c.at(-1),c[0],A,g))continue;
    let prev=1<<last;
    for(let i=0;i<c.length;i++){
     const a=c[i],b=c[(i+1)%c.length],m=(A>>a)&1;let next=0;
     for(let l=0;l<2;l++)if(prev>>l&1)for(let r=0;r<2;r++)if((m||l+r===1)&&(!r||allowed(a,b,A,g)))next|=1<<r;
     prev=next;
    }
    if(prev>>last&1)ok=true;
   }
   if(!ok)return false;
  }
  return true;
 }
 function enumerate(i,A,prev){
  if(i===n){if(A&&!(prev&&(A&1))){masks++;if(feasible(A))return A;}return 0;}
  return enumerate(i+1,A,false)||(!prev?enumerate(i+1,A|(1<<i),true):0);
 }
 const A=enumerate(0,0,false);return {A,masks};
}
let seed=9237;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
function gen(n,parts){
 for(let tries=0;tries<1000;tries++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}let F=[],at=0;
  for(let p of parts){F.push(a.slice(at,at+p));at+=p;}
  if(F.every(c=>c.every((x,i)=>{let d=Math.abs(x-c[(i+1)%c.length]);return d!==1&&d!==n-1;})))return F;
 }
 return null;
}
let stats={samples:0,masks:0,fail:[],by:[]};
for(let n=8;n<=24;n+=2){let params=[];for(let a=3;a<=n/2;a+=2)if((n-a)%2)params.push([a,n-a]);for(let a=3;a<n-8;a+=2)for(let b=a;b<=n-a-4;b+=2){let c=n-a-b;if(c>=4&&c%2===0)params.push([a,b,c]);}
 let s=0,f=0;for(let p of params){for(let k=0;k<10;k++){let F=gen(n,p);if(!F)continue;let x=check(n,F);stats.samples++;stats.masks+=x.masks;s++;if(!x.A){f++;if(stats.fail.length<8)stats.fail.push({n,F,masks:x.masks});break;}}}
 stats.by.push({n,s,f});if(n>=18&&f>0)break;
}
console.log(JSON.stringify(stats));