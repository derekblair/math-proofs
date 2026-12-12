const pc=n=>(n.toString(2).split("1").length-1)%2;
let cases=0;
for(let d=1;d<=4;d++){
 const N=1<<d;
 for(let l=1;l<N;l++)for(let sn=0;sn<N;sn++)for(let yy=0;yy<N;yy++)for(let b=0;b<2;b++){
   const counts=[0,0];
   for(let a=0;a<N;a++)if(pc(a&l)===b)counts[pc((yy^sn^a)&l)]++;
   if(counts[pc((yy^sn)&l)^b]!==N/2 || counts[1^(pc((yy^sn)&l)^b)]!==0)throw Error("partition");
   cases++;
 }
}
for(let T=1;T<=9;T++){
 let dot=0n,norm=0n;
 for(let i=0;i<1<<T;i++){
  let zeros=0;for(let j=0;j<T;j++)if(!(i>>j&1))zeros++;
  let x=3n**BigInt(zeros)*4n**BigInt(T-zeros);
  if(i===0)dot=x;
  norm+=x*x;
 }
 if(dot!==3n**BigInt(T)||norm!==5n**BigInt(2*T))throw Error("tensor overlap");
}
let erasureCases=0;
for(let q=2;q<=8;q++)for(let p=0;p<=q;p++)for(let t=0;t<=8;t++){
 const Q=BigInt(q), P=BigInt(p), D=Q-P;
 let revealed=0n;
 for(let mask=1;mask<1<<t;mask++){
   const k=BigInt(mask.toString(2).split("1").length-1);
   revealed+=P**k*D**(BigInt(t)-k);
 }
 if(revealed!==Q**BigInt(t)-D**BigInt(t))throw Error("erasure");
 erasureCases++;
}
console.log({cases,pureTensorCases:9,erasureCases});