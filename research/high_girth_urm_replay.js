// Exact small replays for high_girth_urm_eth.md; no dependencies.
const routeCheck = (() => {
function route(n,edges){
 const all=Array.from({length:n},(_,i)=>i), bags=[all,all.slice(0,-1),all.slice(1),all.filter(i=>i%2===0&&i<n-1),all.filter(i=>i%2===1&&i<n-1)];const events=bags.map(()=>[]);
 edges.forEach(([u,v],i)=>{const choices=bags.map((b,j)=>b.includes(u)&&b.includes(v)?j:-1).filter(j=>j>=0);events[choices[(i+u+2*v)%choices.length]].push([u,v]);});
 const nodes=[];function expand(j,parent){for(const e of events[j]){nodes.push({bag:bags[j],parent,e});parent=nodes.length-1;} nodes.push({bag:bags[j],parent});const x=nodes.length-1;for(const k of ([[1,2],[3,4],[],[],[]][j]))expand(k,x);}expand(0,-1);
 const E=[],owner=[],W=[];let N=0;
 for(let i=0;i<nodes.length;i++){const x=nodes[i];x.ids=new Map();for(const v of x.bag){x.ids.set(v,[N,N+1]);owner.push(v,v);N+=2;}const p=nodes[x.parent];const bag=[...x.ids.values()].flat();for(const [v,[I,O]] of x.ids){if(!p?.ids.has(v))E.push([I,O]);else{const [IP,OP]=p.ids.get(v);E.push([I,IP],[OP,O]);bag.push(IP,OP);}}if(x.e){const [u,v]=x.e;E.push([x.ids.get(u)[1],x.ids.get(v)[0]]);}W.push(bag);}
 const iDeg=Array(N).fill(0),oDeg=iDeg.slice();for(const [u,v] of E){iDeg[v]++;oDeg[u]++;if(!W.some(B=>B.includes(u)&&B.includes(v)))throw Error("edge bag");}
 if(Math.max(...iDeg,...oDeg)>2||Math.max(...W.map(x=>x.length))>4*n)throw Error("width or degree");
 for(let v=0;v<N;v++){const bis=W.map((B,i)=>B.includes(v)?i:-1).filter(i=>i>=0);if(bis.filter(i=>!bis.includes(nodes[i].parent)).length!==1)throw Error("disconnected occurrences");}
 return [N,E];
}
function minimum(n,edges){
 const A=Array.from({length:n},()=>[]);for(const [u,v] of edges)A[u].push(v);
 const removed=new Uint8Array(n);let trials=0;
 function cycle(){const c=new Uint8Array(n),path=[];let C=null;function dfs(v){c[v]=1;path.push(v);for(const w of A[v])if(!removed[w]){if(c[w]===1){C=path.slice(path.indexOf(w));return true;}if(!c[w]&&dfs(w))return true;}path.pop();c[v]=2;return false;}for(let v=0;v<n;v++)if(!removed[v]&&!c[v]&&dfs(v))return C;return null;}
 function can(k){trials++;const C=cycle();if(!C)return true;if(!k)return false;for(const v of C){removed[v]=1;const found=can(k-1);removed[v]=0;if(found)return true;}return false;}
 for(let k=0;k<=n;k++)if(can(k))return [k,trials];
}
let cases=0,trials=0,max=0;
for(let n=1;n<=4;n++){const all=[];for(let u=0;u<n;u++)for(let v=0;v<n;v++)if(u!==v)all.push([u,v]);for(let e=0;e<1<<all.length;e+=(n<4?1:19)){const A=all.filter((_,i)=>e>>i&1);const [N,E]=route(n,A),[d,p]=minimum(n,A),[z,q]=minimum(N,E);if(d!==z)throw Error(JSON.stringify([n,A,d,z]));cases++;trials+=p+q;max=Math.max(max,N);}}
return {cases,trials,max};
})();
const gadgetCheck = (() => {
function acyclicMax(n,edges){let best=0;for(let s=0;s<1<<n;s++){let m=s,c=0;while(m){let v=-1;for(let i=0;i<n;i++)if((m>>i&1)&&!edges.some(([u,w])=>w===i&&(m>>u&1))){v=i;break;}if(v<0)break;m^=1<<v;c++;}if(!m)best=Math.max(best,c);}return best;}
function gadget(n,edges,r){const rows=Array(n+(2*r+2)*edges.length).fill(0);for(let i=0;i<n;i++)rows[i]|=1<<i;let j=n;for(const [u,v] of edges){const x=j,s=j++,t=j,y=j++;rows[u]|=1<<s;rows[x]|=1<<s;rows[t]|=(1<<y)|(1<<v);for(let a=0;a<2;a++){let l=x;for(let b=0;b<r;b++){const m=j++;rows[l]|=1<<m;rows[m]|=1<<m;l=m;}rows[l]|=1<<y;}}return rows;}
function urm(rows){const N=1<<rows.length,C=new Uint32Array(N),d=new Uint8Array(N);d[0]=1;let best=0,vis=0;function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}for(let s=0;s<N;s++){if(s){const b=s&-s;C[s]=C[s^b]|rows[31-Math.clz32(b)];}if(!d[s])continue;vis++;best=Math.max(best,pop(s));for(let i=0;i<rows.length;i++)if(rows[i]&~C[s])d[s|1<<i]=1;}return [best,vis];}
function metrics(rows){const n=rows.length,A=Array.from({length:2*n},()=>[]);for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(rows[i]>>j&1){A[i].push(n+j);A[n+j].push(i);}let g=Infinity;for(let root=0;root<2*n;root++){const d=Array(2*n).fill(-1),p=d.slice(),q=[root];d[root]=0;for(let j=0;j<q.length;j++){const x=q[j];for(const y of A[x])if(d[y]<0){d[y]=d[x]+1;p[y]=x;q.push(y);}else if(p[x]!==y)g=Math.min(g,d[x]+d[y]+1);}}return [Math.max(...A.map(x=>x.length)),g];}
function arcSets(n,max){const all=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>[i,j])).flat().filter(([i,j])=>i!==j);let out=[];function go(arr,j){out.push(arr);if(arr.length<max)for(let i=j;i<all.length;i++)go([...arr,all[i]],i+1);}go([],0);return out;}
let cases=0,states=0;
for(const [n,r,c] of [[2,1,2],[3,1,4],[3,2,2],[3,3,2],[3,4,1],[4,1,3]])for(const arcs of arcSets(n,c)){if(Array.from({length:n},(_,i)=>[arcs.filter(([u])=>u===i).length,arcs.filter(([,v])=>v===i).length]).flat().some(x=>x>2))continue;const rows=gadget(n,arcs,r),[actual,vis]=urm(rows),[d,g]=metrics(rows),expected=(2*r+2)*arcs.length+acyclicMax(n,arcs);if(actual!==expected||g<4*r+2||d>3)throw Error(JSON.stringify({n,r,arcs,actual,expected,d,g}));cases++;states+=vis;}
return {cases,states};
})();
if (routeCheck.cases !== 285 || routeCheck.trials !== 3045 ||
    gadgetCheck.cases !== 403 || gadgetCheck.states !== 31134660) {
  throw new Error("Unexpected replay totals");
}
console.log(JSON.stringify({routeCheck,gadgetCheck}));
