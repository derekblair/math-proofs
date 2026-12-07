// Independent exact literal replay of the two-square obstruction.
const n=17,B=[[16,11,14,9],[3,6,8,1],[2,4,10],[15,13,0],[12,7,5]];
const red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;
let E=Array.from({length:n},(_,i)=>[i,(i+1)%n]),gm=Array(n).fill(0),
    adj=Array.from({length:n},(_,i)=>[(i+1)%n,(i+n-1)%n]);
for(let c of B)for(let i=0;i<c.length;i++){
  let a=c[i],b=c[(i+1)%c.length],d=c[(i+c.length-1)%c.length];
  if(red(a,b))throw Error("overlap");gm[a]=(1<<b)|(1<<d);adj[a].push(b,d);E.push([a,b]);
}
if(new Set(B.flat()).size!==n||adj.some(a=>new Set(a).size!==4))throw Error("bad degree");
let independent=0,weak=0,hc=0,alt=null,minCut=n;
for(let s=1;s<1<<n;s++){
  let rs=((s<<1)&((1<<n)-1))|(s>>(n-1));
  if(!(rs&s)){
    independent++;rs|=(s>>1)|((s&1)<<(n-1));
    if(Array.from({length:n},(_,j)=>j).every(j=>!(rs>>j&1)||(s&gm[j])))weak++;
  }
  let c=0;for(let i=0;i<n;i++)if(s>>i&1)c++;
  if(c>=2&&c<=n-2)minCut=Math.min(minCut,E.filter(([a,b])=>(s>>a&1)!==(s>>b&1)).length);
}
function dfs(w,s){
  if(w.length===n){if(adj[w.at(-1)].includes(0)&&w[1]<w.at(-1)){hc++;if(!alt&&w.some((a,i)=>a!==i))alt=w}return}
  for(let j of adj[w.at(-1)])if(!(s>>j&1))dfs([...w,j],s|1<<j);
}
dfs([0],1);
function connected(mask){
  let allowed=((1<<n)-1)^mask,root=0;while(!(allowed>>root&1))root++;
  let reached=1<<root;
  for(let j=0;j<n;j++)for(let [a,b] of E)if((allowed>>a&1)&&(allowed>>b&1)&&((reached>>a&1)||(reached>>b&1)))reached|=(1<<a)|(1<<b);
  return reached===allowed;
}
let triples=0;
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  if(!connected((1<<a)|(1<<b)|(1<<c)))throw Error("disconnected");triples++;
}
if(independent!==3570||weak!==0||hc!==672||minCut!==6||triples!==680)throw Error("unexpected");
console.log({independent,weak,hc,alt,minCut,triples,status:"PASS"});

// Random explicit shortcut color and domination witnesses, all four prescriptions.
let seed=123456;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
let total=0,choices=0;
for(let k=1;k<=10;k++){
  let done=0;
  for(let t=0;t<10000&&done<60;t++){
    let n=4+3*k,vs=Array.from({length:n},(_,i)=>i);
    for(let i=n-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[vs[i],vs[j]]=[vs[j],vs[i]]}
    let B=[vs.slice(0,4)];for(let i=4;i<n;i+=3)B.push(vs.slice(i,i+3));
    const red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;
    if(B.some(c=>c.some((a,i)=>red(a,c[(i+1)%c.length]))))continue;
    done++;total++;
    for(let d of B[0]){
      let a=Array.from({length:n},()=>new Set()),ring=Array.from({length:n},(_,i)=>i).filter(x=>x!==d);
      function join(x,y){a[x].add(y);a[y].add(x)}
      ring.forEach((x,i)=>join(x,ring[(i+1)%ring.length]));
      for(let c0 of B){let c=c0.filter(x=>x!==d);for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)join(c[i],c[j])}
      let col=Array(n).fill(-1);
      function rec(){
        let x=-1,opts;
        for(let v of ring)if(col[v]===-1){
          let o=[0,1,2].filter(c=>![...a[v]].some(y=>col[y]===c));if(!o.length)return false;
          if(x<0||o.length<opts.length){x=v;opts=o}
        }
        if(x<0)return true;
        for(let c of opts){col[x]=c;if(rec())return true}
        col[x]=-1;return false;
      }
      if(!rec())throw Error("no coloring");
      let p=(d+n-1)%n,q=(d+1)%n,co=[0,1,2].find(c=>c!==col[p]&&c!==col[q]);
      let S=new Set([d,...ring.filter(x=>col[x]===co)]);
      if(S.size!==k+2||[...S].some(x=>S.has((x+1)%n)))throw Error("bad stable");
      for(let c of B)for(let i=0;i<c.length;i++)if(!S.has(c[i])&&!S.has(c[(i+1)%c.length])&&!S.has(c[(i+c.length-1)%c.length]))throw Error("not dominate");
      choices++;
    }
  }
}
if(total!==600||choices!==2400)throw Error("wrong census");
console.log({total,choices,status:"PASS"});
