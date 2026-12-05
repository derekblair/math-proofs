"use strict";
const targets=[4,8,16];
const lifts=(l,j)=>targets.some(k=>2*l-j<=k&&k<=3*l-2*j);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(test,label){if(!test)throw Error(label);}

function palette(){
 const rows=Array.from({length:9},(_,i)=>{
  const d=3+i;
  return Array.from({length:Math.min(7,d)+1},(_,j)=>j).filter(j=>!lifts(d,j));
 });
 check(eq(rows,[[1,3],[3],[0,1,4,5],[2,3,6],[3,4,5,7],[5,6,7],[0,1,6,7],[0,1,2,3],[0,1,2,3,4,5]]),"allowed unmarked counts");
 const used={
  4:[0,1,2,4],5:[2,3],6:[1,4,5],7:[2,6],8:[0,1,2,3,4],
  9:[2,3,4,5],10:[4,5,6,7],11:[6,7]
 };
 for(const [l,js] of Object.entries(used))for(const j of js)check(lifts(+l,j),"forbidden "+l+"/"+j);
 return rows;
}

function run(){
 const allowed=palette(), terminals={};
 let zeroSq=[];
 for(let q=0;q<=1;q++){
  let max=-Infinity;
  for(let h4=0;h4<=5;h4++)for(let h5=0;h5<=1-q;h5++)
   for(let s=0;s<=7;s++)for(let b3=0;b3<=7;b3++){
    if(4*h4+5*h5+3*s+3*b3+3*q>21)continue;
    const h=h4+h5;
    const upper=14*q+2*s+h*(h-1)+Math.min(h4+2*h5,h*b3)-30;
    max=Math.max(max,upper);
   }
  check(max<0,"T0 Q"+q);zeroSq.push(max);
 }
 terminals.zeroTriangleSmallSquare=zeroSq;

 check(28+2-30<6&&4===4,"T0 Q2 square budget and neighbors");
 const plain=Array.from({length:4},(_,h)=>15+(h>=2?0:1)+2*Math.floor((18-4*h)/3)+h*(h-1)+h-30);
 plain.push(15+1+2*4+2-30);
 check(plain.every(x=>x<0),"T1 Q0 costs");terminals.oneTriangleNoSquare=plain;

 for(const [a,i,c] of [[1,0,4],[0,1,4]])check(-4+2*(a+i+c)<7,"T1 two squares");
 for(const [a,i,h] of [[1,0,2],[0,1,1],[0,1,0]])check(-1+i+2+2*a+h<6,"T1 one square cost");
 check(3+2+2<=7,"T1 square and heptagon");
 for(let b=1;b<=4;b++)check((3+b)-2<6,"T1 square and hexagons");
 check(4+2*2+2*2<14,"T2 one square");
 for(let beta=0;beta<=5;beta++){
  const i=Math.min(2,2*(5-beta)), b=Math.floor(3*beta/2);
  check(-4+2*i+2*b<14,"T2 Q0 long cap");
 }
 check(-8+4+8<7,"T2 octagon");
 check(16+2*4+2*2<30,"T2 final long degree");

 check(12+2*3<21,"T3 Q1 m cap");
 for(const [beta,b] of [[0,0],[2,2],[3,4],[4,6]]){
  const i=Math.min(3,2*(4-beta));
  check(4+2*i+2*b<21,"T3 Q0 long cap");
 }
 for(const [i,b] of [[2,2],[0,3]])check(4+2*i+2*b-1<14,"T3 S5 long cap");
 check(4+2*4<14,"T3 two hexagon anchors");
 check(Math.floor((-3+2*2+2*2+2*3-2)/3)===3,"T3 final pentagon cap");

 check(8*4-20+8+2*4<35,"T4 Q1 m cap");
 const caps={9:1,10:3,11:5};
 let three=[];
 for(let a=9;a<=11;a++)for(let b=a;b<=11;b++)for(let c=b;c<=11;c++)
  if(a+b+c<=29){
   check(caps[a]+caps[b]+caps[c]<8,"T4 three long faces");
   three.push([a,b,c]);
  }
 terminals.fourTrianglesThreeLong=three;
 check(Math.floor((2*4+2*4-4)/3)===4,"T4 fourth long face");
 check(12+2*4<21,"T4 Q0 long cap");
 check(Math.floor((-4+2*3+2+2*2-2)/3)===2&&1+3<6,"T4 five-U heptagon");

 const heavy=[
  {t:7,i:0,b:0,j:0},{t:6,i:2,b:0,j:0},
  {t:5,i:0,b:2,j:2},{t:5,i:3,b:0,j:0}
 ];
 for(const {t,i,b,j} of heavy){
  const m=Math.floor((8*t-20+2*i+2*b)/7);
  check(3*t-2*(i+j)>m*(m-1),"triangle corner budget");
 }
 check(Math.floor((-5+8+8-2)/3)===3,"five triangles equality");
 check(6*2>9+2&&7*2>9+2,"long face unmarked capacity");
 return {allowed,terminals,higherTriangleCases:heavy.length,survivors:0};
}

console.log(JSON.stringify(run(),null,2));

