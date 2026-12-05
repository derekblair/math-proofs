const assert=require("node:assert/strict"),S=1000000n,beta=2001258n;
function check(t,L,d,s,F){
 t=BigInt(t);L=BigInt(L);d=BigInt(d);s=BigInt(s);F=BigInt(F);const B=S-L;
 const vals=[F*28n-45n*S,8n*(F-S)-17n*L,F-S-2n*B+d,F-t-d,13n*(F-t)-5n*s,F*S-beta*(t-s),B*S-d*(S+B)];
 assert(vals.every(x=>x>=0n));
 return {tau:String(t),L:String(L),chunk:String(d),threshold:String(s),budget:String(F),margins:vals.map(String)};
}
const a=check(1722000,470000,200000,722660,1999950),b=check(1500000,400000,350000,630000,1850000);
const num=2n*(13n*beta+5n*S),den=18n*beta;
assert(num*500n>861n*den);
console.log(JSON.stringify({a,b,strictThreshold:[String(num),String(den)]}));
