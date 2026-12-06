"use strict";
const {optimizer}=require("./solver");
const pairs=n=>Array.from({length:n},(_,u)=>Array.from({length:n-u-1},(_,k)=>[u,u+k+1])).flat();
function decomposition(n,m,join){
  const B=Array.from({length:n},(_,i)=>i);
  const start=()=>B.reduce((a,i)=>({k:"iv",B:B.slice(0,i+1),a}),{k:"leaf",B:[]});
  const range=Array.from({length:m},(_,i)=>i);
  const branch=ids=>ids.reduce((a,e)=>({k:"e",B,a,e}),start());
  let T=join?{k:"j",B,a:branch(range.filter(i=>i%2===0)),b:branch(range.filter(i=>i%2===1))}:branch(range);
  for(let j=n-1;j>=0;j--)T={k:"fv",B:B.slice(0,j),a:T};
  return T;
}
function perfect(n,E,X){
  if(!X)return 1;
  const u=Math.clz32(X&-X)^31;let r=0;
  for(const [a,b] of E){
    const v=a===u?b:b===u?a:-1;
    if(v>=0&&(X>>v&1))r+=perfect(n,E,X^(1<<u)^(1<<v));
  }
  return r;
}
let graphs=0,tests=0,joins=0;
for(let n=0;n<=4;n++){
  const P=pairs(n);
  for(let mask=0;mask<(1<<P.length);mask++){
    const E=P.filter((_,i)=>(mask>>i&1)!==0);
    let exp=0;
    for(let X=0;X<(1<<n);X++)if(perfect(n,E,X)===1)
      exp=Math.max(exp,X.toString(2).replaceAll("0","").length/2);
    graphs++;
    for(let j=0;j<2;j++){
      const a=optimizer(decomposition(n,E.length,j),E);let X=0;
      for(const i of a.edges){
        const [u,v]=E[i];const z=(1<<u)|(1<<v);
        if(X&z)throw Error("not a matching"); X|=z;
      }
      if(a.value!==exp||a.edges.length!==exp||perfect(n,E,X)!==1)
        throw Error(JSON.stringify({n,E,a,exp}));
      tests++;joins+=a.stats.joins;
    }
  }
}
console.log(JSON.stringify({graphs,tests,joins,maxWidth:3}));
