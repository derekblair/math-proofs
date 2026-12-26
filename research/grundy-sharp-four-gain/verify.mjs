import assert from 'node:assert/strict';
function edge(a,i,j){a[i]|=1<<j;a[j]|=1<<i;}
function gain(a,x,y){
 const n=a.length,b=[...a,0,0];
 for(const [i,j] of [[x,n],[n,n+1],[n+1,y]])edge(b,i,j);
 return {b,g:score(b)-score(a)};
}
function score(a,rows=a){const d=new Uint8Array(1<<a.length);
 for(let s=d.length-1;s>=0;s--)for(const r of rows)if((s|r)!==s)d[s]=Math.max(d[s],1+d[s|r]);return d[0];}
function count(x){let z=0;for(;x;x&=x-1)z++;return z;}
function good(a){return a.every((r,i)=>count(r)>=2&&a.slice(i+1).every(s=>count(s&r)<=1));}
function old4(a,x,y,k=4,seen=1<<x){if(k===0)return x===y;if(x===y)return false;
 return a.some((_,i)=>(a[x]&(1<<i))!==0&&(seen&(1<<i))===0&&old4(a,i,y,k-1,seen|(1<<i)));
}
let checks=0,six=0;
for(let n=2;n<=8;n++)for(let left=1;left<n;left++){
 const right=n-left, limit=1<<(left*right);
 for(let m=0;m<limit;m++){
  const a=Array(n).fill(0);
  for(let i=0;i<left;i++)for(let j=0;j<right;j++)if(m&(1<<(i*right+j)))edge(a,i,left+j);
  if(n===8&&!good(a))continue;
  for(const [first,end] of [[0,left],[left,n]])for(let x=first;x<end;x++)for(let y=x+1;y<end;y++){
   const rows=a.slice(first,end), old=score(a,rows), chopped=score(a,rows.filter((_,i)=>i+first!==x&&i+first!==y));
   assert.equal(2*old,score(a));const v=gain(a,x,y);
   assert(v.g>=0&&v.g<=4);assert.equal(v.g===4,old===chopped);
   checks++;
   if(good(a)&&old4(a,x,y)){six++;assert(good(v.b));assert(v.g<4);}
  }
 }
}
function fixture(t,omit){
 let a=Array(t).fill(0),x,y;
 for(let i=0;i<t;i++)for(let j=i+1;j<t;j++){
  if(omit&&i===0&&j===2)continue;
  const k=a.length;a.push(0);edge(a,i,k);edge(a,j,k);
  if(i===0&&j===1)x=k;if(i===2&&j===3)y=k;
 }
 const v=gain(a,x,y);
 assert(good(a)&&good(v.b)&&old4(a,x,y)); assert.equal(v.g,4);
 assert.equal(score(a),2*t-2);assert.equal(score(v.b),2*t+2);
 return [a.length,v.b.length,score(a),score(v.b),x,y];
}
const witnesses=[fixture(4,true),fixture(4,false),fixture(5,false)];
assert.deepEqual(witnesses.map(t=>t.slice(0,4)),[[9,11,6,10],[10,12,6,10],[15,17,8,12]]);
console.log({checks,six,witnesses});
