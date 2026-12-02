const fs=require("node:fs");
const tr=n=>Array.from({length:n},(_,i)=>i);
const pairs=(A,f)=>A.flatMap(i=>A.filter(j=>i<j&&f(i,j)).map(j=>[i,j]));
const prism=(k,path=false)=>pairs(tr(2*k),(i,j)=>Math.abs(i-j)===k || (Math.floor(i/k)===Math.floor(j/k)&&(j-i===1||!path&&j-i===k-1)));
const target={
 k4:pairs(tr(4),()=>true), k33:pairs(tr(6),(i,j)=>i<3&&j>=3), cube:prism(4),
 tri_prism:prism(3), five_prism:prism(5), ladder_P5:prism(5,true),
 petersen:pairs(tr(10),(i,j)=>j-i===5||j<5&&([1,4].includes(j-i))||i>=5&&([2,3].includes(j-i)))
};
const check=(n,edges)=>{const M=tr(n).map(()=>tr(n).map(()=>false));for(const [i,j] of edges){if(!(0<=i&&i<n&&0<=j&&j<n&&i!==j&&!M[i][j]))throw Error("invalid edge");M[i][j]=M[j][i]=true;}return M;};
for(const F of process.argv.slice(2).flatMap(path=>JSON.parse(fs.readFileSync(path,"utf8")))){
 const A=check(F.n,F.edges),B=check(F.n,target[F.name]),p=[],taken=new Set();
 function go(i){if(i===F.n)return true;
 for(let j=0;j<F.n;j++)if(!taken.has(j)&&p.every((pj,k)=>A[k][i]===B[pj][j])){
  p.push(j);taken.add(j);if(go(i+1))return true;p.pop();taken.delete(j);
 }return false;}
 if(!go(0))throw Error(F.name+" misidentified");
 console.log(F.name+" "+p.join(","));
}
