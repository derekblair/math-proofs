const P=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)P.push([i,j]);
function pop(x){let n=0;for(;x;x&=x-1)n++;return n}
let bySize=Array(11).fill(0),examples=[],checks=0;
function test(mask){
 let pp=P.filter((_,i)=>mask>>i&1),n=5+pp.length,all=(1<<n)-1;
 let nb=Array.from({length:n},(_,i)=>1<<i);
 for(let c=5;c<n;c++){for(let v=5;v<n;v++)nb[c]|=1<<v;for(let v of pp[c-5]){nb[c]|=1<<v;nb[v]|=1<<c}}
 let ok3=false;
 for(let a=0;a<n&&!ok3;a++)for(let b=a;b<n&&!ok3;b++)for(let c=b;c<n;c++)if((nb[a]|nb[b]|nb[c])===all){ok3=true;break}
 if(!ok3)return null; // gamma>=3 by construction
 let misses=[];for(let a=0;a<n;a++)for(let b=a;b<n;b++)misses.push([a,b,all^(nb[a]|nb[b])]);
 const col=Array(n).fill(-1),cls=[0,0,0];
 function rec(i,maxc){
   checks++;
   // can prune if a pair already dominates after completing all current color classes.
   let assigned=(1<<i)-1;
   for(let [a,b,m] of misses){if((m&assigned)!==m)continue;
     let ca=col[a]>=0?cls[col[a]]:0,cb=col[b]>=0?cls[col[b]]:0;
     if((m&~(ca|cb))===0)return false;}
   if(i===n)return true;
   for(let c=0;c<=Math.min(2,maxc+1);c++){col[i]=c;cls[c]|=1<<i;
     if(rec(i+1,Math.max(c,maxc)))return true;
     cls[c]^=1<<i;col[i]=-1;
   }return false;
 }
 return rec(0,-1);
}
for(let mask=1;mask<1024;mask++){
 let t=test(mask);
 if(t===false){let m=pop(mask);bySize[m]++;examples.push([m,mask,P.filter((_,i)=>mask>>i&1)]);}
}
examples.sort((a,b)=>a[0]-b[0]);console.log({bySize,checks,first:examples.slice(0,5)});