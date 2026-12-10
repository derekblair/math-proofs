"use strict";
const D=65536n;
function lb(h,e){let lo=D,hi=2n*D;while(hi-lo>1){const m=(hi+lo)>>1n;if(m**BigInt(e)<=D**BigInt(e)<<(3n*BigInt(h)))lo=m;else hi=m;}return lo;}
const f=(x,y)=>D**4n+x*D**3n+x*y*D**2n+x*x*y*D+x*x*y*y;
const survivors=[];
for(let p=0;p<=26;p++)for(let q=0;q<=22;q++)for(let e=0;e<=66;e++)if(Math.max(2*p,2*q,p+q+18)<=e&&e<=Math.min(3*p,3*q)){
const x=lb(e-2*p,e),y=lb(e-2*q,e);if(BigInt(q)*D**4n>=f(x,y)&&BigInt(p)*D**4n>=f(y,x))survivors.push([p,q,e]);}
if(JSON.stringify(survivors)!=="[[24,22,64],[25,22,65],[26,22,66]]")throw survivors;
const moments=[3*(112+360)-40,3*(110+352)-20];
if(moments[0]<=21*64||moments[1]<=21*65)throw moments;
const profiles=[];
for(let a=0;a<=22;a++)for(let b=0;b<=22-a;b++)for(let c=0;c<=22-a-b;c++){
const d=22-a-b-c;if(b+2*c+3*d===24&&2*c+6*d<=6)profiles.push([a,b,c,d]);}
if(JSON.stringify(profiles)!=="[[0,20,2,0],[0,21,0,1],[1,18,3,0]]")throw profiles;
const E=[];
for(let i=0;i<7;i++)for(let d of [0,1,3]){const j=26+E.length/2;E.push([i,j],[7+(i+d)%7,j]);}
let n=14;
for(const [a,b] of [[0,4],[1,6],[2,5],[3,13],[7,16],[8,18],[9,15],[10,19],[11,14]])E.push([n,26+a],[n++,26+b]);
for(const a of [12,17,20])E.push([n,26+a],[n++,47]);
const G=Array.from({length:48},()=>[]);for(const [a,b] of E){if(a>=26||b<26||G[a].includes(b))throw [a,b];G[a].push(b);G[b].push(a);}
for(let i=0;i<48;i++)if(G[i].length!==(i>=14&&i<26?2:3))throw [i,G[i]];
const cyc={};
for(const k of [4,6,8])for(let u=0;u<48&&!cyc[k];u++){
 function go(P){if(P.length===k)return G[P.at(-1)].includes(u)?P:null;for(const v of G[P.at(-1)])if(v>u&&!P.includes(v)){const w=go([...P,v]);if(w)return w;}return null;}
 cyc[k]=go([u]);
}
if(cyc[4]||cyc[6]||!cyc[8])throw cyc;
function d(a,l,p){if(!l)return 1;return G[a].filter(x=>x!==p).reduce((s,x)=>s+d(x,l-1,a),0);}
const hp={},hq={};
for(const [i,j] of E){const x=d(i,0,j)+d(i,2,j)+d(i,4,j)+d(j,1,i)+d(j,3,i), y=d(j,0,i)+d(j,2,i)+d(j,4,i)+d(i,1,j)+d(i,3,j);hp[x]=(hp[x]??0)+1;hq[y]=(hq[y]??0)+1;}
if(JSON.stringify(hp)!=='{"17":6,"21":18,"25":42}'||JSON.stringify(hq)!=='{"16":3,"20":9,"22":54}')throw {hp,hq};
console.log(JSON.stringify({survivors,moments,profiles,cyc,hp,hq}));
