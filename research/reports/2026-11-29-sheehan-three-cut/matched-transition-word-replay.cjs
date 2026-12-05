"use strict"; const assert=require("node:assert/strict");
function matchingTree(w,k,cyclic=true){let n=w.length,E=[];for(let i=0;i<n-(cyclic?0:1);i++)if(w[i]!==w[(i+1)%n])E.push([i,w[i],w[(i+1)%n]]);
 function rec(pos,used,p){if(new Set(p).size===1)return true;for(let j=pos;j<E.length;j++){let [i,a,b]=E[j],v=1n<<BigInt(i)|1n<<BigInt((i+1)%n);if((used&v)!==0n||p[a]===p[b])continue;let q=p.map(x=>x===p[b]?p[a]:x);if(rec(j+1,used|v,q))return true;}return false;}
 return rec(0,0n,Array.from({length:k},(_,i)=>i));}
function check(k){
 let parts=[];function rec(p,max){if(p.length===k){parts.push(p);return;}for(let x=0;x<=max+1;x++)rec([...p,x],Math.max(max,x));}rec([0],0);
 let id=new Map(parts.map((p,i)=>[p.join(","),i])),start=id.get(Array.from({length:k},(_,i)=>i).join(",")),goal=0,L=parts.length;
 let merge=(p,a,b)=>{if(p[a]===p[b])return -1;let q=p.map(x=>x===p[b]?p[a]:x),m=new Map();return id.get(q.map(x=>{if(!m.has(x))m.set(x,m.size);return m.get(x)}).join(","))};
 let mt=parts.map(p=>Array.from({length:k},(_,a)=>Array.from({length:k},(_,b)=>merge(p,a,b))));
 const f=(p,a,b)=>1n<<BigInt(4*p+2*a+b),pow=Array.from({length:k},(_,i)=>3**i),digit=(n,c)=>Math.floor(n/pow[c])%3,inc=(n,c)=>n+(digit(n,c)<2?pow[c]:0);
 let st=[],idx=new Map(),trans=0;
 function put(last,count,mask){if(mask&15n)return;if(idx.has(last+"|"+count+"|"+mask))return;idx.set(last+"|"+count+"|"+mask,st.length);st.push({last,count,mask})}
 for(let c=0;c<=1;c++)put(c,inc(inc(0,0),c),f(start,0,0)|(c?f(mt[start][0][c],1,1):0n));
 for(let i=0;i<st.length;i++){let {last,count,mask}=st[i];if(count===3**k-1){let ok=false;for(let p=0;p<L;p++)if((mask&f(p,0,0))&&mt[p][last][0]===goal)ok=true;assert(ok);}
 for(let c=0;c<k;c++){if(c>0&&!digit(count,c-1))continue;let next=0n;
 for(let p=0;p<L;p++)for(let a=0;a<2;a++){if(mask&(f(p,a,0)|f(p,a,1)))next|=f(p,a,0);let m=mt[p][last][c];if(m>=0&&(mask&f(p,a,0)))next|=f(m,a,1);}put(c,inc(count,c),next);trans++;}
 }return {k,states:st.length,trans};}
const checks=[check(4),check(5)];assert.deepEqual(checks.map(x=>x.states),[257,6070]);
const counter2=[4,4,1,3,0,0,3,2,5,5,2,1];assert(!matchingTree(counter2,6));
const w=[];for(let i=0;i<6;i++)w.push(i<3?0:1,...Array(5).fill(i+2));assert.equal(w.length,36);let centers=w.map((x,i)=>x<2?i:-1).filter(x=>x>=0),E=w.map((x,i)=>[i,(i+1)%w.length]).filter(([a,b])=>w[a]!==w[b]);assert(E.every(([a,b])=>centers.includes(a)||centers.includes(b)));assert.equal(centers.length,6);assert(!matchingTree(w,8));
const blue=[];for(let c=0;c<8;c++){let v=w.map((x,i)=>x===c?i:-1).filter(x=>x>=0),ord=c<2?v:[0,2,4,1,3].map(i=>v[i]);for(let i=0;i<ord.length;i++)blue.push([ord[i],ord[(i+1)%ord.length]]);}
assert(blue.every(([a,b])=>Math.abs(a-b)!==1&&Math.abs(a-b)!==35));assert.equal(blue.length,36);
let cnt=0,word=[0],rem=[2,3,3,3];function census(){if(word.length===12){cnt++;assert(matchingTree(word,4));return;}for(let c=0;c<4;c++)if(rem[c]){rem[c]--;word.push(c);census();word.pop();rem[c]++;}}census();
console.log(JSON.stringify({checks,balancedFourWordCensus:cnt,eightComponentQuartic:36,transitionMatchingBound:6,counter2}));
