
const E=[];
function chain(a,b,n,label){let x=a;for(let i=1;i<=n;i++){const y=i===n?b:label+i;E.push([x,y]);x=y;}}
for(let n of [2,3])chain("a","x",n,"L"+n+"-");
for(let n of [5,6,7])chain("b","y",n,"U"+n+"-");
E.push(["t","x"],["t","y"]);
const power=n=>n>=4&&Number.isInteger(Math.log2(n));
function lengths(Q,a,b){
 const L=new Set(),dfs=(x,S)=>{if(x===b){L.add(S.length-1);return;}
  for(const e of Q)if(e.includes(x)){
   const y=e[0]===x?e[1]:e[0];if(!S.includes(y))dfs(y,[...S,y]);
  }
 };dfs(a,[a]);return [...L].sort((a,b)=>a-b);
}
const bridgeMasks=[];
for(let m=0;m<8;m++){
 const Q=[...E.map(e=>e.map(x=>"L:"+x)),...E.map(e=>e.map(x=>"R:"+x))];
 const pn=["a","b","t"], qn=["b","a","t"];
 const M=new Map();
 for(let i=0;i<3;i++){
   if(m&(1<<i))Q.push(["L:"+pn[i],"R:"+qn[i]]);
   else M.set("R:"+qn[i],"L:"+pn[i]);
 }
 const D=[], seen=new Set();
 for(let [a,b] of Q){a=M.get(a)??a;b=M.get(b)??b;if(a===b)continue;
   const k=[a,b].sort().join("|");if(seen.has(k))continue;seen.add(k);D.push([a,b]);}
 let cs=new Set();
 for(let i=0;i<D.length;i++){
    const [a,b]=D[i];for(const n of lengths(D.filter((_,j)=>i!==j),a,b))cs.add(n+1);
 }
 if([...cs].some(power))throw [m,[...cs]];
 bridgeMasks.push([...cs].sort((a,b)=>a-b));
}
console.log({A:lengths(E,"a","t"),B:lengths(E,"b","t"),C:lengths(E,"a","b"),bridgeMasks});

