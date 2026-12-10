function assert(x,s){if(!x)throw Error(s)}
let optimizations=0,cycles=0,topWeights=0;
for(let k=3;k<=80;k++)for(let r=2;2*r<=k+1;r++)for(let m=0;m<=100;m++){
 const top=L=>k*Math.floor(L/r)+L%r, out=M=>Math.floor(2*k*M/(k+1));
 const expected=k*Math.floor(m/r)+out(m%r);
 let brute=-1;for(let M=0;M<=m;M++){brute=Math.max(brute,top(m-M)+out(M));optimizations++}
 assert(expected===brute,[k,r,m,expected,brute].join(','));
 // Explicit maximum packing: q at each special vertex; cyclic outside blocks from remainder.
 let q=Math.floor(m/r),u=m%r,s=out(u);
 let deg=Array(2*k).fill(0);
 for(let a=0;a<s;a++)for(let t=0;t<k+1;t++)deg[(a*(k+1)+t)%(2*k)]++;
 assert(Math.max(...deg)<=u&&r*q+Math.max(...deg)<=m,'cycle');
 assert(k*q+s===expected,'weight');cycles++;
}
for(let k=3;k<=7;k++)for(let r=2;2*r<=k+1;r++)for(let m=0;m<=8;m++){
 let max=0;
 function rec(a,prev,left,sum){if(a===k){max=Math.max(max,sum);topWeights++;return}
 const lim=Math.min(prev,a<r?left:prev);
 for(let w=0;w<=lim;w++)rec(a+1,w,a<r?left-w:left,sum+w)
 }
 rec(0,m,m,0);
 assert(max===k*Math.floor(m/r)+m%r,'top');
}
console.log({optimizations,cycles,topWeights})
