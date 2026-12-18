const ok=(p,m)=>{if(!p)throw Error(m)},b=(x,i)=>(x>>>i)&1;
function w(x){let q=0;for(;x;x&=x-1)q++;return q;}
let cases=0,pairs=0,signPatterns=0;
for(let l=1;l<=8;l++){
 const n=12*l, ed=[];
 for(let i=0;i<3*l;i++)ed.push([i,3*l+i]);
 // 6l other coords, isolated safe ones 4l, then row/col zeros may have arbitrary irrelevant edges.
 for(let i=10*l;i<n-1;i++)ed.push([i,i+1]);
 function mk(x,y){let z=Array(n).fill(0);for(let i=0;i<l;i++){z[i]=b(x,i);z[3*l+i]=b(y,i);}
  for(let i=0;i<l-w(x);i++)z[l+i]=1;
  for(let i=0;i<l-w(y);i++)z[3*l+2*l+i]=1;
  for(let i=6*l;i<10*l;i++)z[i]=1;return z;}
 for(let x=0;x<1<<l;x++)for(let y=0;y<1<<l;y++){
   let z=mk(x,y);ok(z.reduce((a,c)=>a+c)===n/2,"middle grade");ok(z.slice(0,3*l).reduce((a,c)=>a+c)===l,"left quota");
   ok(ed.every(([a,c])=>!z[a]||!z[c])===((x&y)===0),"literal independent set equals DISJ");pairs++;}
 for(let x=0;x<1<<l;x++){let pattern=0;for(let i=0;i<l;i++){let z=mk(x,1<<i);
  if(ed.every(([a,c])=>!z[a]||!z[c]))pattern|=1<<i;}
  ok(pattern===(((1<<l)-1)^x),"singleton shattering");signPatterns++;}
 cases++;
}
console.log({cases,pairs,signPatterns});