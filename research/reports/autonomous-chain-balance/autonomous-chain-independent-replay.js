// Node or equivalent V8. Exact integer grid replay for long-chain class.
console.log(JSON.stringify((()=>{
let tested=0,claim=0,maxRatio=0,min=1,w;function seq(r,m){let out=[];function f(a,l){if(a.length===r){out.push(a);return;}for(let i=l;i<=m;i++)f([...a,i],i)}f([],0);return out}
for(let d=0;d<=3;d++)for(let u=0;u<=3;u++)for(let k=6;k<=10;k++)for(let r=1;r<=4;r++)for(let rel of seq(r,d))for(let dead0 of seq(r,u)){let dead=dead0.map(v=>d+k+v),N=d+k+u,e=0,T=0,C=Array.from({length:r},()=>Array(k).fill(0));function f(v,l,A){if(v===r){e++;T+=A.filter(g=>g<d+2||g>=d+k-1).length;for(let i=0;i<r;i++)for(let j=1;j<=k;j++)if(A[i]>=d+j)C[i][j-1]++;return}for(let a=Math.max(rel[v],l);a<=dead[v];a++){A.push(a);f(v+1,a,A);A.pop()}}f(0,0,[]);tested++;if(T*(d+k+u+1)>e*r*(d+u+4))throw JSON.stringify({d,u,k,r,rel,dead,e,T});maxRatio=Math.max(maxRatio,T*(d+k+u+1)/(e*r*(d+u+4)));
if(2*k>=d+u+10){claim++;let max=Math.max(...C.flat().map(c=>Math.min(c,e-c)));if(3*max<e)throw JSON.stringify({d,u,k,r,rel,dead,e,C});if(max/e<min){min=max/e;w={d,u,k,r,rel,dead,e,max,T}}}}
return {tested,claim,maxRatio,min,w};
})()));