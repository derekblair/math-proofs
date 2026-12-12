const P=[0n,1n,0n,5n,3n,15n,15n,31n,63n,127n,255n,511n,1023n,2047n], H=[31n,47n,79n], J=[8191n,12287n,14335n];
const bit=i=>1n<<BigInt(i),V=P.map((_,i)=>i);
const assert=require("node:assert/strict");
const count=(x,m)=>{if(!m)return 1n;let ans=0n;
 for(const i of V)if((m&bit(i))&&!(P[i]&~x))ans+=count(x|bit(i),m^bit(i));
 return ans;
};
for(const v of V){assert.equal(P[v]>>BigInt(v),0n);for(const u of V)if(P[v]&bit(u))assert.equal(P[u]&~P[v],0n);}
const D=Math.max(...V.map(i=>V.filter(j=>j!==i&&!(P[Math.max(i,j)]&bit(Math.min(i,j)))).length));
for(const [k,L] of [[5,H],[13,J]])for(const S of L){assert.equal(V.filter(i=>S&bit(i)).length,k);for(const i of V)if(S&bit(i))assert.equal(P[i]&~S,0n);}
for(const a of H)for(const b of J)assert.equal(a&~b,0n);
const M=H.map(a=>J.map(b=>count(a,b^a)));
const cmp=(i,j,a,b)=>M[i][a]*M[j][b]-M[j][a]*M[i][b];
const by=(i,j)=>[0,1,2].sort((a,b)=>cmp(i,j,a,b)<0n?-1:1);
assert.deepEqual(by(0,1),[0,2,1]);assert.deepEqual(by(0,2),[2,0,1]);
console.log({D,M:M.map(x=>x.map(String)),middle:[by(0,1)[1],by(0,2)[1]],d01:[cmp(0,1,0,2),cmp(0,1,2,1)].map(String),d02:[cmp(0,2,2,0),cmp(0,2,0,1)].map(String)});
