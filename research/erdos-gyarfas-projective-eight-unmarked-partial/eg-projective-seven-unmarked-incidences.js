"use strict";
const lifts=(l,j)=>[4,8,16].some(k=>2*l-j<=k&&k<=3*l-2*j);
const pop=x=>{let z=0;while(x){x&=x-1;z++;}return z;};
const U=127;
const bits=x=>[1,2,4,8,16,32,64].filter(y=>x&y);
const table={3:[1],4:[3],5:[4,5],6:[2,3,6],7:[3,4,5,7],8:[5,6,7]};
function validUU(F,all){
 const edges=all.filter(X=>X!==F).map(X=>F.mask&X.mask).filter(x=>pop(x)===2);
 if(new Set(edges).size!==edges.length)return false;
 for(const v of bits(F.mask))if(edges.filter(x=>x&v).length>2)return false;
 // Any cycle of forced consecutive pairs must be the entire face boundary.
 for(let set=F.mask;set;set=(set-1)&F.mask){
  if(pop(set)===F.d)continue;
  if(edges.filter(x=>(x&set)===x).length>=pop(set))return false;
 }
 return true;
}
function mustFit(A,F){
 const ts=[];
 for(const X of A){
  const meet=X.mask&F.mask;
  if(pop(meet)>2)return false;
  if(meet&&lifts(X.d+F.d-2,pop(X.mask|F.mask)))return false;
  if(X.d===3&&meet)ts.push(X);
 }
 const all=A.concat(F);
 if(all.some(X=>!validUU(X,all)))return false;
 for(const v of bits(F.mask)){
  const around=A.filter(X=>X.mask&v);
  if(around.length>=3)return false;
  if(around.length===2&&lifts(F.d+around[0].d+around[1].d-6,pop(F.mask|around[0].mask|around[1].mask)-1))
   return false;
 }
 if(ts.length>F.d-pop(F.mask))return false;
 for(let k=1;k<=ts.length;k++)if(lifts(F.d+k,pop(F.mask)))return false;

 const squares=A.filter(q=>q.d===4&&(q.mask&F.mask));
 for(const q of squares)if(ts.length&&lifts(F.d+3,pop(q.mask|F.mask)))return false;
 if(squares.length===2&&lifts(F.d+4,pop(squares[0].mask|squares[1].mask|F.mask)))return false;
 return true;
}
function base(t,q){
 const A=[];
 for(let i=0;i<t;i++)A.push({d:3,mask:1<<i});
 for(let i=0;i<q;i++)A.push({d:4,mask:7<<(t+3*i)});
 return A;
}
function enumerate(d,A,callback){
 const F=Array.from({length:U},(_,i)=>i+1).filter(mask=>table[d].includes(pop(mask)))
  .map(mask=>({d,mask})).filter(X=>mustFit(A,X));
 function rec(i,list){
  callback(list);
  for(let j=i;j<F.length;j++){const x={...F[j]};if(mustFit(A.concat(list),x))rec(j,list.concat(x));}
 }
 rec(0,[]);
}
function maxHex(A,t){
 let max=0,atTriangle=0,profiles=0,witness=[];
 enumerate(6,A,B=>{
  if(B.length>max){max=B.length;witness=B;}
  atTriangle=Math.max(atTriangle,B.filter(x=>x.mask&((1<<t)-1)).length);
  profiles++;
 });
 return {max,atTriangle,profiles,witness};
}
function run(){
 const controls=[];
 const guard=(flag,msg,example)=>{if(!flag)throw Error(msg+" "+JSON.stringify(example));};
 for(const [t,q,hMax,sMax,uMax] of [[0,2,0,0,0],[1,2,0,0,0],[1,1,4,1,1],[2,1,2,0,1],[3,1,0,0,0],[4,1,0,0,0],[4,0,4,1,1]]){
  const A=base(t,q), normal=maxHex(A,t);
  guard(normal.max<=hMax&&normal.atTriangle<=uMax,"ordinary hex profile "+t+"/"+q,normal);
  let maxS=0,maxHG=0,sf=0,joint=[0,0,0];
  enumerate(7,A,S=>{
   maxS=Math.max(maxS,S.length);sf++;
   if(t===1&&q===1&&S.length){
    const z=maxHex(A.concat(S),t);
    guard(z.max<=(S.length===2?0:2),"joint heptagon/hexagon profile",{S,z});
    joint[S.length]=Math.max(joint[S.length],z.max);
   }
  });
  guard(maxS<=sMax,"heptagon profile "+t+"/"+q,maxS);
  if(t===1&&q===1)enumerate(5,A,P=>{
   if(!P.length)return;
   const z=maxHex(A.concat(P),t);maxHG=Math.max(maxHG,z.max);
   guard(z.max<=1,"heavy pentagon hex profile",{P,z});
  });
  const {witness,...norm}=normal;
  controls.push({t,q,...norm,maxS,sf,maxHG,joint});
 }
 return controls;
}

console.log(JSON.stringify(run(),null,2));

