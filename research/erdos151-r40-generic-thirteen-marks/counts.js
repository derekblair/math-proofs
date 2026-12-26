'use strict';
const a=require('node:assert/strict');
const T=[140,129,118,104,95,86],f=[29,19,11,2,0,0];
for(let d=4;d<=9;d++)a.equal(d*d+T[d-4],8*d+95+f[d-4]);
a.deepEqual(T.map((x,i)=>x+9*(4+i)),[176,174,172,167,167,167]);
const c=[0,0,1,1,2,3,4,4],R=(t,d)=>Math.floor((t-d-5)/3)+c[d]+3;
for(let p=4;p<=9;p++)for(let q=4;q<=9;q++)if(p+q<=13)a(f[p-4]+f[q-4]>=13+8*(13-p-q));
const cases=[];
for(let E=322;E<=360;E++)for(let H=0;H<=65;H++)if(169+8*H<=24*E-7600&&2*E<=655-H)cases.push([E,H]);
a.deepEqual(cases,[[324,0],[325,0],[325,1],[325,2],[325,3],[326,0],[326,1],[326,2],[326,3],[327,0],[327,1]]);
for(const [m,t,u] of [[144,36,7],[145,34,3]]){
 a.equal(t,324-2*m);a(t-Math.floor((13*6+Math.floor(u*u/4))/3)>=6);
}
a(5+(655-2*327)<334-327);a(52+(655-2*327)<54);
a.equal(5+(655-2*326),334-326);
const checked=[];
for(const [t,m,dmin,dmax] of [[32,147,3,5],[34,146,5,7],[31,147,2,5],[33,146,3,7],[35,145,5,7],[34,145,3,5],[35,145,4,6]]){
 const vals=[];for(let d=dmin;d<=dmax;d++){a(m+R(t,d)<=160);vals.push(R(t,d));}
 a(m+Math.floor((t-5)/3)+3<=160);
 checked.push([t,m,vals]);
}
a(145+Math.floor((35-8-5)/3)+4+3<=160);
a(145+Math.floor(22/3)+4+3<=160);
console.log(JSON.stringify({T,f,cases,checked}));
console.log('R40-COUNTS-PASS');
