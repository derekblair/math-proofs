let seed=832719;const rnd=n=>((seed=(Math.imul(seed,1103515245)+12345)>>>0)%n);
let cases=0, assignments=0, guesses=0, unique=0, termChecks=0;
for(let tr=0;tr<96;tr++){
 const n=5+tr%3, q=2+tr%4, gates=Array.from({length:n},(_,i)=>({op:"input",i}));let special=[];
 for(let j=0;j<q;j++){
   gates.push({op:"or",ids:Array.from({length:3},()=>rnd(gates.length))});
   gates.push({op:"and",ids:Array.from({length:2},()=>rnd(gates.length))});
   let terms=Array.from({length:6},()=>({lits:Array.from({length:1+rnd(5)},()=>({id:rnd(gates.length),flip:rnd(2)})),w:BigInt(rnd(11)-5)*((1n<<71n)+9n)}));
   special.push(gates.length);gates.push({op:"ptf",terms,theta:BigInt(rnd(5)-2)*((1n<<71n)+9n),j});
 }
 gates.push({op:"or",ids:[gates.length-1,rnd(gates.length)]});
 const evaluate=(x,guess)=>{let v=[],match=true;for(let g of gates){
  let z;switch(g.op){
   case"input":z=(x>>g.i)&1;break;
   case"or":z=+g.ids.some(i=>v[i]);break;
   case"and":z=+g.ids.every(i=>v[i]);break;
   case"ptf": {let t=g.terms.reduce((s,a)=>s+a.w*BigInt(a.lits.every(l=>(v[l.id]^l.flip)===1)),0n);z=+(t>=g.theta);if(guess!==null){let b=(guess>>g.j)&1;if(b!==z)match=false;z=b;}break;}
  }v.push(z);
 }return {out:v.at(-1),match,v}};
 let literal=0, decomposed=0;
 for(let x=0;x<1<<n;x++){assignments++;let actual=evaluate(x,null);literal+=actual.out;let count=0;
  for(let b=0;b<1<<q;b++){guesses++;let z=evaluate(x,b);if(z.match){count++;decomposed+=z.out;if(z.out!==actual.out)throw Error("value");}}
  if(count!==1)throw Error("nonunique");unique++;
 }
 if(decomposed!==literal)throw Error("count");
 // independent literal expansion of a small output junta truth table
 for(let i=0;i<16;i++){const d=1+rnd(5),f=Array.from({length:1<<d},()=>rnd(2)),terms=f.flatMap((v,a)=>v?[a]:[]);
  for(let b=0;b<1<<d;b++){const s=terms.reduce((sum,a)=>sum+ +(a===b),0);if(s!==f[b])throw Error("disjoint terms");termChecks++;}
 }
 cases++;
}
console.log(JSON.stringify({cases,assignments,guesses,unique,termChecks}));