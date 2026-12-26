let seed=886644;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);let cases=0,assignments=0,decodedBits=0,thresholdChecks=0;
for(let run=0;run<150;run++){
 const n=6+run%7,b=2+run%5,blocks=[];for(let i=0;i<n;i+=b)blocks.push({i,l:Math.min(b,n-i)});
 const ops=Array.from({length:n},(_,i)=>({type:"in",i}));
 for(let j=0;j<20;j++)ops.push({type:["and","or","xor","not"][rnd(4)],a:rnd(ops.length),b:rnd(ops.length)});
 const evaluate=bits=>{let vals=[];for(let o of ops){let z=o.type==="in"?bits[o.i]:o.type==="and"?vals[o.a]&vals[o.b]:o.type==="or"?vals[o.a]|vals[o.b]:o.type==="xor"?vals[o.a]^vals[o.b]:1-vals[o.a];vals.push(z)}return vals.at(-1)};
 let original=0, compiled=0;
 for(let x=0;x<1<<n;x++){assignments++;let bits=Array.from({length:n},(_,i)=>(x>>i)&1);let dec=[];
  for(let block of blocks){let s=bits.slice(block.i,block.i+block.l).reduce((v,x,t)=>v+(x<<t),0);let t=Array.from({length:(1<<block.l)+1},(_,a)=>+(s>=a));thresholdChecks+=t.length-2;
   let z=t.slice(0,-1).map((v,i)=>v&&!t[i+1]?i:-1).filter(x=>x>=0);if(z.length!==1||z[0]!==s)throw Error("unary");
   for(let j=0;j<block.l;j++){let recovered=0;for(let a=0;a<1<<block.l;a++)if((a>>j)&1) recovered|=t[a]& (1-t[a+1]);if(recovered!==bits[block.i+j])throw Error("decode");decodedBits++;dec.push(recovered);}
  }
  original+=evaluate(bits);compiled+=evaluate(dec);
 }
 if(original!==compiled)throw Error("count");cases++;
}
console.log(JSON.stringify({cases,assignments,decodedBits,thresholdChecks}));