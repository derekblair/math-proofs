import assert from 'node:assert/strict';
const ix=(j,u)=>4*((j+8)&7)+((u+4)&3);
const add=(x,y)=>ix((x>>2)+(y>>2),(x&3)+(y&3));
const neg=x=>ix(-(x>>2),-(x&3));
const reps=[[0,2],[1,0],[1,1],[1,2],[1,3],[2,1],[3,0],[3,1],[4,0],[4,1],[4,2]].map(z=>ix(...z));
const masks=[
 [0,1,6,7,8,9,14,15,16,17,22,23,24,25,30,31],
 [0,3,4,5,9,10,14,15,16,19,20,21,25,26,30,31],
].map(z=>new Set(z));
const shape=masks.map(T=>{
 assert.equal(T.size,16);
 const count=z=>[...T].filter(x=>T.has(add(x,z))).length;
 return reps.map(z=>count(z)+(neg(z)===z?0:count(neg(z))));
});
assert.deepEqual(shape,[[0,0,16,32,16,16,0,16,16,16,0],[0,16,32,16,0,16,16,0,16,16,0]]);
const mean=shape[0].map((x,j)=>(x+shape[1][j])/2);
assert.deepEqual(mean,[0,8,24,24,8,16,8,8,16,16,0]);
const twiceCos=[[2,0],[0,1],[0,0],[0,-1],[-2,0],[0,-1],[0,0],[0,1]];
const diff=reps.map(z=>{
 const [j,u]=[z>>2,z&3], a=twiceCos[j], b=twiceCos[(j+2*u)&7];
 const k=neg(z)===z?1:2;
 return a.map((v,i)=>(v-b[i])*k/2);
});
assert.deepEqual(diff,[[2,0],[0,0],[0,2],[0,2],[0,0],[2,0],[0,0],[0,0],[0,0],[-2,0],[-2,0]]);
const gt=(a,b)=>a>0&&b>=0 || a>=0&&b>0 || a>0&&b<0&&a*a>2*b*b || a<0&&b>0&&2*b*b>a*a;
assert(gt(-7,5));       // sqrt(2) > 7/5, so g > 48/125.
assert(8*48>3*125);     // g > 3/8 for the period reduction.
assert(48*25>9*125);    // g > 9/25 for the sparse cut tests.
assert(1*29*200<3*250*10); // (1/10)(29/250)<3/200 in the zero branch.
assert(100*32*(125-96)<250*(1024-576)); // 5.76+32*(29/250)<10.24.
assert(544*125-1000*48<256*125); // 5.44-10*(48/125)<2.56.
console.log(JSON.stringify({masks:2,coefficients:22,leastCoefficients:11,average:mean}));
