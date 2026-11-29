const p=3,n=6;
const id=()=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i===j)));
function multiply(a,b,depth=5) {
 const out=id();
 for(let i=0;i<n;i++) for(let j=i+1;j<n&&j-i<=depth;j++) {
  let v=0;for(let k=i;k<=j;k++)v+=a[i][k]*b[k][j];
  out[i][j]=v%p;
 }
 return out;
}
function inverse(a){
 const r=id();
 for(let i=n-1;i>=0;i--)for(let j=i+1;j<n;j++){
  let v=0;for(let k=i+1;k<=j;k++)v+=a[i][k]*r[k][j];
  r[i][j]=(p-v%p)%p;
 }
 return r;
}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const mp=(...w)=>w.reduce((z,y)=>multiply(z,y),id());
const comm=(a,b)=>mp(a,b,inverse(a),inverse(b));
const x=id();for(let i=0;i<n-1;i++)x[i][i+1]=1;

const y=id(); y[0][1]=1; y[2][3]=1;
const c=comm(x,y),d=comm(c,x),e=comm(c,d);
if(e[0][5]!==1) throw Error("second derived subgroup witness failed");

const footprint=[[0,0,0],[1,0,0],[0,-1,0],[1,-1,0],[0,-2,0],[1,-2,0],[0,-3,0],[1,-3,1],
 [0,-3,1],[1,-2,1],[0,-2,1],[1,-2,2],[0,-2,2],[1,-1,2],[0,-1,1],[1,0,1]];
const coordinates=[[0,0],[1,0],[0,1]];
let word=footprint.map(([s,x,y],i)=>{
 const [,a,b]=footprint[(i+1)%16];
 const mark=coordinates.findIndex(([u,v])=>u===(1-2*s)*(a-x)&&v===(1-2*s)*(b-y));
 if(mark<0)throw Error("base cycle edge missing");
 return mark;
});
const moves=[id(),x,y], backward=moves.map(inverse), m=101;
function walk(word,depth) {
 const path=[];
 let g=id(),u=0,v=0;
 for(let i=0;i<word.length;i++){
  path.push([i%2,u,v,g]);
  const j=word[i],s=1-2*(i%2);
  [u,v]=[u+s*coordinates[j][0],v+s*coordinates[j][1]];
  g=multiply(g,(s>0?moves:backward)[j],depth);
 }
 return {path,g,u,v};
}
function check(word,depth){
 const {path,g,u,v}=walk(word,depth);
 const mod=x=>(x%m+m)%m;
 const vertices=new Set(path.map(([s,x,y,g])=>JSON.stringify([s,mod(x),mod(y),g])));
 if(u%m||v%m||!eq(g,id())||vertices.size!==word.length||word.length<4||
    (word.length&(word.length-1)))throw Error("not a simple dyadic cycle");
 return path;
}
const reverse=word=>[...word].reverse(), rotate=(word,i)=>word.slice(i).concat(word.slice(0,i));
const records=[];
for(const [lower,upper] of [[0,1],[1,3],[3,5]]){
 const path=check(word,lower);
 const xs=path.map(([,x])=>x), lo=Math.min(...xs),hi=Math.max(...xs);
 const left=path.findIndex(([s,x,y])=>!s&&x===lo&&y===0);
 const right=path.findIndex(([s,x,y])=>!s&&x===hi&&y===0);
 if(left<0||right<0||path.some(([s,x,y])=>s&&x===lo&&y===0))throw Error("open port missing");
 const a=rotate(word,right),b=rotate(word,left);
 const bridge=Array.from({length:word.length},(_,i)=>i%2?0:1);
 const bLoop=bridge.concat(b,reverse(bridge));
 const av=walk(a,upper).g, bv=walk(bLoop,upper).g;
 if(!eq(multiply(comm(av,bv),id(),upper),id()))throw Error("cover kernel should be abelian");
 let factor=1;
 if(!eq(av,id())){
  if(eq(av,bv)){word=a.concat(reverse(bLoop));factor=4;}
  else if(eq(av,multiply(inverse(bv),id(),upper))){word=a.concat(bLoop);factor=4;}
  else{word=a.concat(bLoop,reverse(a),reverse(bLoop));factor=8;}
 }
 const lifted=check(word,upper);
 const span=Math.max(...lifted.map(v=>v[1]))-Math.min(...lifted.map(v=>v[1]));
 if(lifted.some(v=>v[2]<0||v[2]>2))throw Error("lift left the strip");
 records.push({depth:upper,factor,length:word.length,span});
}

if (word.length !== 512) throw Error("unexpected example length");
console.log({secondDerivedCorner:e[0][5],records,verticesInCycle:word.length});
