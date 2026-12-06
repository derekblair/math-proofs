let seed=112233; const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n); let cases=0,checks=0,ties=0;
for(let tr=0;tr<100;tr++){const k=3+tr%3,d=1+tr%3,q=1+tr%3,r=7+tr%5,m=8+tr%5,N=1<<k;
 const V=Array.from({length:q},()=>Array.from({length:m},()=>BigInt(rnd(17)-8)));
 const U=Array.from({length:r},()=>Array.from({length:q},()=>BigInt(rnd(21)-10)*((1n<<72n)+1n)));
 const W=U.map(row=>Array.from({length:m},(_,i)=>row.reduce((s,u,j)=>s+u*V[j][i],0n)));
 const f=Array.from({length:m},()=>{let a=rnd(N),b=rnd(N)&a;return x=>+((x&a)===b)});
 const theta=Array.from({length:r},(_,i)=>W[i].reduce((s,w,j)=>s+w*BigInt(f[j](0)),0n));
 for(let x=0;x<N;x++){let z=V.map(row=>row.reduce((s,w,i)=>s+w*BigInt(f[i](x)),0n));for(let i=0;i<r;i++){const lhs=W[i].reduce((s,w,j)=>s+w*BigInt(f[j](x)),-theta[i]);const rhs=U[i].reduce((s,u,j)=>s+u*z[j],-theta[i]);if(lhs!==rhs)throw Error("rank");if(!lhs)ties++;checks++;}}
 cases++;
} console.log(JSON.stringify({cases,checks,ties}));