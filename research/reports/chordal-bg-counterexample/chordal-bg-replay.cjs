const n=15,all=(1<<n)-1,pairs=[];
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push([i,j]);
const adj=Array.from({length:n},(_,i)=>1<<i);
for(let c=5;c<n;c++){for(let d=5;d<n;d++)adj[c]|=1<<d;for(const i of pairs[c-5]){adj[c]|=1<<i;adj[i]|=1<<c}}
let initialPairs=0;for(let i=0;i<n;i++)for(let j=i;j<n;j++){if((adj[i]|adj[j])===all)throw Error('gamma<=2');initialPairs++;}
if((adj[5]|adj[12]|adj[4])!==all)throw Error('gamma witness');
// Check every induced subset: no induced subgraph on >=4 vertices has every degree equal to 2.
function pop(x){let n=0;while(x){x&=x-1;n++}return n}
let induced=0;for(let s=1;s<=all;s++){if(pop(s)<4)continue;induced++;let deg2=true;for(let v=0;v<n;v++)if((s>>v&1)&&pop(adj[v]&s)!==3){deg2=false;break;}if(deg2)throw Error('induced 2reg '+s)}
// Independent direct enumeration of every set partition into at most three color classes.
let partitions=0,pairChecks=0;
const cls=[0,0,0],color=Array(n).fill(0),closed=Array(n);
function rec(i,maxc){if(i===n){
 partitions++;for(let v=0;v<n;v++)closed[v]=adj[v]|cls[color[v]];
 for(let u=0;u<n;u++)for(let v=u;v<n;v++){pairChecks++;if((closed[u]|closed[v])===all)return;}
 throw Error('counterexample coloring '+color.join(''));
 }
 for(let c=0;c<=Math.min(2,maxc+1);c++){color[i]=c;cls[c]|=1<<i;rec(i+1,Math.max(c,maxc));cls[c]^=1<<i;}
}
rec(0,-1);
console.log({initialPairs,induced,partitions,pairChecks});
