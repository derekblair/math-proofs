"use strict";
const assert=(b,msg)=>{if(!b)throw Error(msg);};
const pop=x=>{let n=0;for(;x;x&=x-1)++n;return n;};
const sets=(n,d)=>Array.from({length:1<<n},(_,i)=>i).filter(x=>pop(x)===d);
let st=9248341;
const rand=m=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>11)%m;};
function rank(rows){const B=new Map;for(let x of rows)while(x){let p=31-Math.clz32(x);if(!B.has(p)){B.set(p,x);break;}x^=B.get(p);}return B.size;}
let graphs=0, phaseBoxes=0, contractionChecks=0, cylinderChecks=0;
for(let d=2;d<=4;d++)for(let itr=0;itr<16;itr++){
 const n=2*d,N=1<<n, all=N-1, front=Array.from({length:d},(_,i)=>3<<(2*i)), cutoff=1<<(2*(d-2));
 const edges=sets(n+1,d).filter(()=>rand(2));  // Last variable is arbitrarily frozen.
 const fixed=rand(2)<<n;
 const h=x=>edges.reduce((w,e)=>w^+(((x|fixed)&e)===e),0);
 const trans=edges.filter(e=>(e>>n)===0&&front.every(B=>pop(B&e)===1));
 let cube=0,fromRank=0;
 for(let a=0;a<cutoff;a++){
  const rows=[0,1].map(v=>[0,1].reduce((r,w)=>{
   const tail=(1<<(n-4+v))+(1<<(n-2+w));
   const bit=trans.reduce((x,e)=>x^(+( (e&(all^((1<<(n-4))-1)))===tail && ((e&a)&((1<<(n-4))-1))===(e&((1<<(n-4))-1)) )),0);
   return r+(bit<<w);
  },0));
  const want=1<<(4-rank(rows));let actual=0;
  for(let b=0;b<16;b++){
   const q=a|(b<<(n-4)), base=rand(N);
   let lit=0;
   for(let s=0;s<1<<d;s++){
    const dm=front.reduce((z,B,i)=>z|((s>>i&1)?q&B:0),0);
    lit^=h(base^dm);
   }
   const simple=trans.reduce((z,e)=>z^+((q&e)===e),0);
   assert(lit===simple,"box cancellation reduces to transversal tensor");
   actual+=lit?-1:1; ++phaseBoxes;
  }
  assert(actual===want,"bilinear average agrees with contraction rank");
  fromRank+=want;cube+=actual;++contractionChecks;
 }
 assert(cube===fromRank&&cube>=0,"cube mass");
 for(let trial=0;trial<10;trial++){
  const cuts = Array.from({length:d-1},(_,i)=>front.reduce((m,B,j)=>m|((i===j||d===4&&j===d-1)?B:0),0));
  assert(cuts.every(s=>s!==0&&s!==all),"each cut has both retained sides");
  const label=cuts.map(()=>Array.from({length:2},()=>Array.from({length:N},()=>rand(5))));
  const value=cuts.map(()=>Array.from({length:2},()=>Array.from({length:N},()=>rand(3)-1)));
  let dot=0;
  for(let z=0;z<N;z++){
   let p=h(z)?-1:1;
   for(let i=0;i<cuts.length;i++){
    const x=z&cuts[i],y=z&(all^cuts[i]);
    p*=label[i][0][x]===label[i][1][y]?value[i][0][x]*value[i][1][y]:0;
   }
   dot+=p;
  }
  const power=1n<<BigInt(d);
  assert(BigInt(dot)**power<=BigInt(cube)*BigInt(N)**(power-1n),"mixed-cut box correlation");
  ++cylinderChecks;
 }
 ++graphs;
}
console.log(JSON.stringify({graphs,phaseBoxes,contractionChecks,cylinderChecks}));
