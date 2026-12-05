"use strict";
function sheehanSupportSrc(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let N=1<<n,adj=Array.from({length:n},()=>[]),bi=Array.from({length:n},()=>[]),red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;for(let i=0;i<n;i++){adj[i].push([(i+1)%n,-1],[(i+n-1)%n,-1]);}
 for(let k=0;k<n;k++){let [a,b]=blue[k];adj[a].push([b,k]);adj[b].push([a,k]);bi[a].push(k);bi[b].push(k);}
 let rhs=new Set(),lhs=new Set(),target=[],basis=new Map(),paths=0,cpaths=0,alt=0,nonclose=0,inserted=0;
 function toggle(set,x){if(set.has(x))set.delete(x);else set.add(x)}
 function key(a,b,m){return (a*n+b)*N+m}
 function orient(p,U){let s=p[0],t=p[1],w=p.at(-1),v=p.at(-2),out=[];if(red(v,w))out.push(key(s,t,U));for(let f of bi[w])if(!(U>>f&1))out.push(key(s,t,U|(1<<f)));return out;}
 function insert(col){while(col.length){let pivot=col.at(-1),old=basis.get(pivot);if(!old){basis.set(pivot,col);inserted++;return true;}col=xor(col,old);}return false;}
 function add(p,U){if(p[0]>p.at(-1))return;paths++;let rev=p.slice().reverse(),col=orient(p,U).concat(orient(rev,U)).sort((a,b)=>a-b);for(let x of col)toggle(lhs,x);
 let s=p[0],w=p.at(-1),close=adj[s].find(x=>x[0]===w);
 if(close){cpaths++;let mask=U|(close[1]<0?0:1<<close[1]);toggle(rhs,key(s,p[1],mask));toggle(rhs,key(w,p.at(-2),mask));if(mask===0){for(let x of col)if(x%N!==0)target=xor(target,[x]);}else alt++;}
 else{nonclose++;insert(col);}
 }
 function dfs(p,seen,U){if(p.length===n){add(p,U);return;}for(let [v,k] of adj[p.at(-1)])if(!(seen>>v&1))dfs([...p,v],seen|(1<<v),U|(k<0?0:1<<k));}
 for(let s=0;s<n;s++)dfs([s],1<<s,0);
 if(lhs.size!==rhs.size||[...lhs].some(x=>!rhs.has(x)))throw Error("parity identity");
 let residue=target.slice();while(residue.length){let b=basis.get(residue.at(-1));if(!b)break;residue=xor(residue,b);}
 return {n,paths,cpaths,alt,nonclose,rank:inserted,rows:lhs.size,defect:target.length,obstruction:residue.length>0};
}
let out=[];for(let tr=0;tr<64;tr++){let n=[8,10,12,14][tr%4],parts=tr%3===0?[n]:tr%3===1?[3,n-3]:n>=12?[3,3,n-6]:[4,n-4];let b=fixture(n,parts);if(b)out.push({...analyze(n,b),parts});}return out;
}
function sheehanSupportLocal(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let N=1<<n,adj=Array.from({length:n},()=>[]),bi=Array.from({length:n},()=>[]),red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;for(let i=0;i<n;i++){adj[i].push([(i+1)%n,-1],[(i+n-1)%n,-1]);}
 for(let k=0;k<n;k++){let [a,b]=blue[k];adj[a].push([b,k]);adj[b].push([a,k]);bi[a].push(k);bi[b].push(k);}
 let rhs=new Set(),lhs=new Set(),target=[],basis=new Map(),localBases=new Map(),paths=0,cpaths=0,alt=0,nonclose=0,inserted=0;
 function toggle(set,x){if(set.has(x))set.delete(x);else set.add(x)}
 function key(a,b,m){return (a*n+b)*N+m}
 function orient(p,U){let s=p[0],t=p[1],w=p.at(-1),v=p.at(-2),out=[];if(red(v,w))out.push(key(s,t,U));for(let f of bi[w])if(!(U>>f&1))out.push(key(s,t,U|(1<<f)));return out;}
 function insert(col,basisArg=basis){while(col.length){let pivot=col.at(-1),old=basisArg.get(pivot);if(!old){basisArg.set(pivot,col);if(basisArg===basis)inserted++;return true;}col=xor(col,old);}return false;}
 function add(p,U){if(p[0]>p.at(-1))return;paths++;let rev=p.slice().reverse(),col=orient(p,U).concat(orient(rev,U)).sort((a,b)=>a-b);for(let x of col)toggle(lhs,x);
 let s=p[0],w=p.at(-1),close=adj[s].find(x=>x[0]===w);
 if(close){cpaths++;let mask=U|(close[1]<0?0:1<<close[1]);toggle(rhs,key(s,p[1],mask));toggle(rhs,key(w,p.at(-2),mask));if(mask===0){for(let x of col)if(x%N!==0)target=xor(target,[x]);}else alt++;}
 else{nonclose++;insert(col);for(let pp of [p,rev]){let id=pp[0]*n+pp[1],bb=localBases.get(id)||new Map();localBases.set(id,bb);insert(orient(pp,U).sort((a,b)=>a-b),bb);}}
 }
 function dfs(p,seen,U){if(p.length===n){add(p,U);return;}for(let [v,k] of adj[p.at(-1)])if(!(seen>>v&1))dfs([...p,v],seen|(1<<v),U|(k<0?0:1<<k));}
 for(let s=0;s<n;s++)dfs([s],1<<s,0);
 if(lhs.size!==rhs.size||[...lhs].some(x=>!rhs.has(x)))throw Error("parity identity");
 let residue=target.slice();while(residue.length){let b=basis.get(residue.at(-1));if(!b)break;residue=xor(residue,b);}
 let local=0;for(let i=0;i<n;i++)for(let j of [(i+1)%n,(i+n-1)%n]){let id=i*n+j,z=target.filter(x=>Math.floor(x/N)===id),bb=localBases.get(id)||new Map();while(z.length){let b=bb.get(z.at(-1));if(!b)break;z=xor(z,b);}if(z.length)local++;}return {n,paths,cpaths,alt,nonclose,rank:inserted,rows:lhs.size,defect:target.length,obstruction:residue.length>0,local};
}
let out=[];for(let tr=0;tr<64;tr++){let n=[8,10,12,14][tr%4],parts=tr%3===0?[n]:tr%3===1?[3,n-3]:n>=12?[3,3,n-6]:[4,n-4];let b=fixture(n,parts);if(b)out.push({...analyze(n,b),parts});}return out;
}
function sheehanMatchingSupport(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let N=1<<n,adj=Array.from({length:n},()=>[]),bi=Array.from({length:n},()=>[]),red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;for(let i=0;i<n;i++){adj[i].push([(i+1)%n,-1],[(i+n-1)%n,-1]);}
 for(let k=0;k<n;k++){let [a,b]=blue[k];adj[a].push([b,k]);adj[b].push([a,k]);bi[a].push(k);bi[b].push(k);}
 const isMatching=m=>bi.every(b=>b.filter(f=>m>>f&1).length<=1); let rhs=new Set(),lhs=new Set(),target=[],basis=new Map(),localBases=new Map(),paths=0,cpaths=0,alt=0,nonclose=0,inserted=0;
 function toggle(set,x){if(set.has(x))set.delete(x);else set.add(x)}
 function key(a,b,m){return (a*n+b)*N+m}
 function orient(p,U){let s=p[0],t=p[1],w=p.at(-1),v=p.at(-2),out=[];if(red(v,w))out.push(key(s,t,U));for(let f of bi[w])if(!(U>>f&1))out.push(key(s,t,U|(1<<f)));return out.filter(x=>isMatching(x%N));}
 function insert(col,basisArg=basis){while(col.length){let pivot=col.at(-1),old=basisArg.get(pivot);if(!old){basisArg.set(pivot,col);if(basisArg===basis)inserted++;return true;}col=xor(col,old);}return false;}
 function add(p,U){if(p[0]>p.at(-1))return;paths++;let rev=p.slice().reverse(),col=orient(p,U).concat(orient(rev,U)).sort((a,b)=>a-b);for(let x of col)toggle(lhs,x);
 let s=p[0],w=p.at(-1),close=adj[s].find(x=>x[0]===w);
 if(close){cpaths++;let mask=U|(close[1]<0?0:1<<close[1]);if(isMatching(mask)){toggle(rhs,key(s,p[1],mask));toggle(rhs,key(w,p.at(-2),mask));}if(mask===0){for(let x of col)if(x%N!==0)target=xor(target,[x]);}else alt++;}
 else{nonclose++;insert(col);for(let pp of [p,rev]){let id=pp[0]*n+pp[1],bb=localBases.get(id)||new Map();localBases.set(id,bb);insert(orient(pp,U).sort((a,b)=>a-b),bb);}}
 }
 function dfs(p,seen,U){if(p.length===n){add(p,U);return;}for(let [v,k] of adj[p.at(-1)])if(!(seen>>v&1))dfs([...p,v],seen|(1<<v),U|(k<0?0:1<<k));}
 for(let s=0;s<n;s++)dfs([s],1<<s,0);
 if(lhs.size!==rhs.size||[...lhs].some(x=>!rhs.has(x)))throw Error("parity identity");
 let residue=target.slice();while(residue.length){let b=basis.get(residue.at(-1));if(!b)break;residue=xor(residue,b);}
 let local=0;for(let i=0;i<n;i++)for(let j of [(i+1)%n,(i+n-1)%n]){let id=i*n+j,z=target.filter(x=>Math.floor(x/N)===id),bb=localBases.get(id)||new Map();while(z.length){let b=bb.get(z.at(-1));if(!b)break;z=xor(z,b);}if(z.length)local++;}return {n,paths,cpaths,alt,nonclose,rank:inserted,rows:lhs.size,defect:target.length,obstruction:residue.length>0,local};
}
let out=[];for(let tr=0;tr<64;tr++){let n=[8,10,12,14][tr%4],parts=tr%3===0?[n]:tr%3===1?[3,n-3]:n>=12?[3,3,n-6]:[4,n-4];let b=fixture(n,parts);if(b)out.push({...analyze(n,b),parts});}return out;
}
function sheehanAbstractSupport(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let N=1<<n,bi=Array.from({length:n},()=>[]),blueAdj=Array.from({length:n},()=>new Set()),red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;
for(let f=0;f<n;f++){let[a,b]=blue[f];bi[a].push(f);bi[b].push(f);blueAdj[a].add(b);blueAdj[b].add(a);}
let match=[];function rec(f,U,V){if(f===n){match.push({U,V});return}rec(f+1,U,V);let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))rec(f+1,U|(1<<f),V|m);}rec(0,0,0);
let ob=0,vars=0,ranks=0;
function redFeasible(V,s,t){let a0=(s+1)%n===t?(s+n-1)%n:s; // removed edge a0: a0->a0+1
 let last=1;for(let off=1;off<n;off++){let i=(a0+off)%n,cur=((V>>i)&1)-last;if(cur!==0&&cur!==1)return false;last=cur;}return last+1===((V>>a0)&1);}
for(let s=0;s<n;s++)for(let t of [(s+1)%n,(s+n-1)%n]){
 let basis=new Map();function insert(col){while(col.length){let p=col.at(-1),v=basis.get(p);if(!v){basis.set(p,col);return;}col=xor(col,v);}}
 for(let {U,V} of match){if(V>>s&1)continue;for(let w=0;w<n;w++){if(w===s||V>>w&1||red(s,w)||blueAdj[s].has(w))continue;if(!redFeasible(V|(1<<s)|(1<<w),s,t))continue;
 let col=[U];for(let f of bi[w]){let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))col.push(U|(1<<f));}insert(col.sort((a,b)=>a-b));vars++;
 }}
 let end=t===(s+1)%n?(s+n-1)%n:(s+1)%n;let target=bi[end].map(f=>1<<f).sort((a,b)=>a-b);while(target.length){let b=basis.get(target.at(-1));if(!b)break;target=xor(target,b);}if(target.length)ob++;ranks+=basis.size;
}return{n,match:match.length,ob,vars,ranks};}
let out=[];for(let tr=0;tr<80;tr++){let n=[8,10,12,14,16][tr%5],parts=tr%3===0?[n]:tr%3===1?[3,n-3]:n>=12?[3,3,n-6]:[4,n-4];let b=fixture(n,parts);if(b)out.push({...analyze(n,b),parts});}return out;
}
function sheehanFourOddSrc(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let N=1<<n,bi=Array.from({length:n},()=>[]),blueAdj=Array.from({length:n},()=>new Set()),red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;
for(let f=0;f<n;f++){let[a,b]=blue[f];bi[a].push(f);bi[b].push(f);blueAdj[a].add(b);blueAdj[b].add(a);}
let match=[];function rec(f,U,V){if(f===n){match.push({U,V});return}rec(f+1,U,V);let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))rec(f+1,U|(1<<f),V|m);}rec(0,0,0);
let ob=0,vars=0,ranks=0;
function redFeasible(V,s,t){let a0=(s+1)%n===t?(s+n-1)%n:s; // removed edge a0: a0->a0+1
 let last=1;for(let off=1;off<n;off++){let i=(a0+off)%n,cur=((V>>i)&1)-last;if(cur!==0&&cur!==1)return false;last=cur;}return last+1===((V>>a0)&1);}
for(let s=0;s<n;s++)for(let t of [(s+1)%n,(s+n-1)%n]){
 let basis=new Map();function insert(col){while(col.length){let p=col.at(-1),v=basis.get(p);if(!v){basis.set(p,col);return;}col=xor(col,v);}}
 for(let {U,V} of match){if(V>>s&1)continue;for(let w=0;w<n;w++){if(w===s||V>>w&1||red(s,w)||blueAdj[s].has(w))continue;if(!redFeasible(V|(1<<s)|(1<<w),s,t))continue;
 let col=[U];for(let f of bi[w]){let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))col.push(U|(1<<f));}insert(col.sort((a,b)=>a-b));vars++;
 }}
 let end=t===(s+1)%n?(s+n-1)%n:(s+1)%n;let target=bi[end].map(f=>1<<f).sort((a,b)=>a-b);while(target.length){let b=basis.get(target.at(-1));if(!b)break;target=xor(target,b);}if(target.length)ob++;ranks+=basis.size;
}return{n,match:match.length,ob,vars,ranks};}
let out=[];for(let tr=0;tr<48;tr++){let n=[12,14,16,18,20][tr%5],parts=tr%3===0?[3,3,3,n-9]:tr%3===1?n===12?[3,3,3,3]:[3,3,3,3,n-12].filter(x=>x>=3):[3,3,5,n-11].filter(x=>x>=3);if(parts.reduce((a,b)=>a+b,0)!==n)continue;let b=fixture(n,parts);if(b)out.push({...analyze(n,b),parts});}return out;
}
function sheehanOddSrc(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let N=1<<n,bi=Array.from({length:n},()=>[]),blueAdj=Array.from({length:n},()=>new Set()),red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;
for(let f=0;f<n;f++){let[a,b]=blue[f];bi[a].push(f);bi[b].push(f);blueAdj[a].add(b);blueAdj[b].add(a);}
let match=[];function rec(f,U,V){if(f===n){match.push({U,V});return}rec(f+1,U,V);let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))rec(f+1,U|(1<<f),V|m);}rec(0,0,0);
let ob=0,vars=0,ranks=0;
function redFeasible(V,s,t){let a0=(s+1)%n===t?(s+n-1)%n:s; // removed edge a0: a0->a0+1
 let last=1;for(let off=1;off<n;off++){let i=(a0+off)%n,cur=((V>>i)&1)-last;if(cur!==0&&cur!==1)return false;last=cur;}return last+1===((V>>a0)&1);}
for(let s=0;s<n;s++)for(let t of [(s+1)%n,(s+n-1)%n]){
 let basis=new Map();function insert(col){while(col.length){let p=col.at(-1),v=basis.get(p);if(!v){basis.set(p,col);return;}col=xor(col,v);}}
 for(let {U,V} of match){if(V>>s&1)continue;for(let w=0;w<n;w++){if(w===s||V>>w&1||red(s,w)||blueAdj[s].has(w))continue;if(!redFeasible(V|(1<<s)|(1<<w),s,t))continue;
 let col=[U];for(let f of bi[w]){let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))col.push(U|(1<<f));}insert(col.sort((a,b)=>a-b));vars++;
 }}
 let end=t===(s+1)%n?(s+n-1)%n:(s+1)%n;let target=bi[end].map(f=>1<<f).sort((a,b)=>a-b);while(target.length){let b=basis.get(target.at(-1));if(!b)break;target=xor(target,b);}if(target.length)ob++;ranks+=basis.size;
}return{n,match:match.length,ob,vars,ranks};}
let out=[];for(let tr=0;tr<48;tr++){let n=[7,9,11,13,15,17][tr%6],parts=tr%3===0?[n]:tr%3===1?[3,n-3]:n>=9?[3,3,n-6]:[n];let b=fixture(n,parts);if(b)out.push({...analyze(n,b),parts});}return out;
}
function sheehanSeparatedSrc(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let N=1<<n,bi=Array.from({length:n},()=>[]),blueAdj=Array.from({length:n},()=>new Set()),red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;
for(let f=0;f<n;f++){let[a,b]=blue[f];bi[a].push(f);bi[b].push(f);blueAdj[a].add(b);blueAdj[b].add(a);}
let match=[];function rec(f,U,V){if(f===n){match.push({U,V});return}rec(f+1,U,V);let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))rec(f+1,U|(1<<f),V|m);}rec(0,0,0);
let ob=0,vars=0,ranks=0;
function redFeasible(V,s,t){let a0=(s+1)%n===t?(s+n-1)%n:s; // removed edge a0: a0->a0+1
 let last=1;for(let off=1;off<n;off++){let i=(a0+off)%n,cur=((V>>i)&1)-last;if(cur!==0&&cur!==1)return false;last=cur;}return last+1===((V>>a0)&1);}
for(let s=0;s<n;s++)for(let t of [(s+1)%n,(s+n-1)%n]){
 let basis=new Map();function insert(col){while(col.length){let p=col.at(-1),v=basis.get(p);if(!v){basis.set(p,col);return;}col=xor(col,v);}}
 for(let {U,V} of match){if(V>>s&1)continue;for(let w=0;w<n;w++){if(w===s||V>>w&1||red(s,w)||blueAdj[s].has(w))continue;if(!redFeasible(V|(1<<s)|(1<<w),s,t))continue;
 let col=[U];for(let f of bi[w]){let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))col.push(U|(1<<f));}insert(col.sort((a,b)=>a-b));vars++;
 }}
 let end=t===(s+1)%n?(s+n-1)%n:(s+1)%n;let target=bi[end].map(f=>1<<f).sort((a,b)=>a-b);while(target.length){let b=basis.get(target.at(-1));if(!b)break;target=xor(target,b);}if(target.length)ob++;ranks+=basis.size;
}return{n,match:match.length,ob,vars,ranks};}
function separated(n,parts){const labels=parts.flatMap((k,i)=>Array(k).fill(i));for(let tries=0;tries<20000;tries++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[labels[i],labels[j]]=[labels[j],labels[i]];}if(labels.some((x,i)=>(x===0&&labels[(i+1)%n]===1)||(x===1&&labels[(i+1)%n]===0)))continue;if([0,1,2].some(x=>labels.filter((y,i)=>x===y&&labels[(i+n-1)%n]!==x).length<2))continue;
let blue=[],ok=true;for(let color=0;color<3;color++){let p=labels.flatMap((x,i)=>x===color?[i]:[]),k=p.length,success=false;for(let z=0;z<200;z++){for(let i=k-1;i>0;i--){let j=rnd(i+1);[p[i],p[j]]=[p[j],p[i]];}if(p.every((v,i)=>Math.abs(v-p[(i+1)%k])!==1&&Math.abs(v-p[(i+1)%k])!==n-1)){success=true;break;}}if(!success){ok=false;break;}for(let i=0;i<k;i++)blue.push([p[i],p[(i+1)%k]]);}
if(ok)return{blue,labels:labels.slice()};}return null;}
let out=[];for(let tr=0;tr<24;tr++){let n=[14,16,18,20][tr%4],parts=[5,5,n-10];let b=separated(n,parts);if(b)out.push({...analyze(n,b.blue),parts,labels:b.labels,blue:b.blue});}return out;
}
function sheehanSingleDeletionSrc(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let bi=Array.from({length:n},()=>[]),blueAdj=Array.from({length:n},()=>new Set());for(let f=0;f<n;f++){let[a,b]=blue[f];bi[a].push(f);bi[b].push(f);blueAdj[a].add(b);blueAdj[b].add(a);}
let found=new Set(),tried=0,matchings=0;let mate=Array(n).fill(-1);
function adjacent(s,w){return s===w||Math.abs(s-w)===1||Math.abs(s-w)===n-1||blueAdj[s].has(w)}
function pathPossible(s,w0){if(mate[w0]<0)return true;let start=mate[w0];if(start===s)return false;function dfs(v,seen){for(let u of [(v+1)%n,(v+n-1)%n]){if(seen>>u&1)continue;if(mate[u]<0){if(!adjacent(s,u))return true;continue;}let w=mate[u];if(seen>>w&1)continue;if(dfs(w,seen|(1<<u)|(1<<w)))return true;}return false;}return dfs(start,(1<<s)|(1<<w0)|(1<<start));}
function rec(f,V){if(f===n){matchings++;for(let s=0;s<n;s++)for(let w0 of [(s+1)%n,(s+n-1)%n]){let key=s*n+w0;if(found.has(key))continue;tried++;if(!pathPossible(s,w0))found.add(key);}return;}
rec(f+1,V);let[a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m)){mate[a]=b;mate[b]=a;rec(f+1,V|m);mate[a]=mate[b]=-1;}}
rec(0,0);return {n,found:found.size,matchings,tried};}
function separated(n,parts){const labels=parts.flatMap((k,i)=>Array(k).fill(i));for(let tries=0;tries<20000;tries++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[labels[i],labels[j]]=[labels[j],labels[i]];}if(labels.some((x,i)=>(x===0&&labels[(i+1)%n]===1)||(x===1&&labels[(i+1)%n]===0)))continue;if([0,1,2].some(x=>labels.filter((y,i)=>x===y&&labels[(i+n-1)%n]!==x).length<2))continue;
let blue=[],ok=true;for(let color=0;color<3;color++){let p=labels.flatMap((x,i)=>x===color?[i]:[]),k=p.length,success=false;for(let z=0;z<200;z++){for(let i=k-1;i>0;i--){let j=rnd(i+1);[p[i],p[j]]=[p[j],p[i]];}if(p.every((v,i)=>Math.abs(v-p[(i+1)%k])!==1&&Math.abs(v-p[(i+1)%k])!==n-1)){success=true;break;}}if(!success){ok=false;break;}for(let i=0;i<k;i++)blue.push([p[i],p[(i+1)%k]]);}
if(ok)return{blue,labels:labels.slice()};}return null;}
let out=[];for(let tr=0;tr<24;tr++){let n=[14,16,18,20][tr%4],parts=[5,5,n-10];let b=separated(n,parts);if(b)out.push({...analyze(n,b.blue),parts,labels:b.labels,blue:b.blue});}return out;
}
function blockMatchCounterSrc(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function fixtureBlock(n,parts){let p=Array.from({length:n},(_,i)=>i);for(let k=0;k<1000;k++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[p[i],p[j]]=[p[j],p[i]];}let out=[],z=0,ok=true;for(let l of parts){let a=p.slice(z,z+l);z+=l;for(let i=0;i<l;i++){let u=a[i],v=a[(i+1)%l];if(Math.abs(u-v)===1){ok=false;break;}out.push([u,v]);}if(!ok)break;}if(ok)return out;}return null;}
function countBlock(n,blue){let cnt=0,examples=[];function check(U,V){if(!U)return;let rm=Array(n-1).fill(0),prev=0;for(let i=0;i<n;i++){let cur=((V>>i)&1)-prev;if(i===n-1){if(cur!==0)return;}else{if(cur!==0&&cur!==1)return;rm[i]=cur;prev=cur;}}
let adj=Array.from({length:n},()=>[]);for(let i=0;i<n-1;i++)if(!rm[i]){adj[i].push(i+1);adj[i+1].push(i);}for(let f=0;f<n;f++)if(U>>f&1){let[a,b]=blue[f];adj[a].push(b);adj[b].push(a);}if(adj.some((x,i)=>x.length!==(i===0||i===n-1?1:2)))throw Error("deg");
let seen=1,v=0,w=adj[0][0],steps=1;while(w!==n-1){if(seen>>w&1)throw Error("cycle");seen|=1<<w;steps++;let z=adj[w][0]===v?adj[w][1]:adj[w][0];v=w;w=z;}if(steps===n-1){cnt++;if(!examples.length)examples=[U,rm];}}
function rec(f,U,V){if(f===n){check(U,V);return;}rec(f+1,U,V);let[a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))rec(f+1,U|(1<<f),V|m);}rec(0,0,0);return {cnt,examples};}
let result=[];for(let tr=0;tr<2000;tr++){let n=5+tr%14,parts=tr%4===0?[n]:tr%4===1&&n>=6?[3,n-3]:tr%4===2&&n>=9?[3,3,n-6]:tr%4===3&&n>=12?[3,3,3,n-9]:[n];let b=fixtureBlock(n,parts);if(!b)continue;let x=countBlock(n,b);if(x.cnt===0){result.push({n,parts,blue:b});if(result.length===15)break;}}return result;
}
function no2OptSrc(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue,K){let N=1<<n,bi=Array.from({length:n},()=>[]),blueAdj=Array.from({length:n},()=>new Set()),red=(a,b)=>Math.abs(a-b)===1||Math.abs(a-b)===n-1;
for(let f=0;f<n;f++){let[a,b]=blue[f];bi[a].push(f);bi[b].push(f);blueAdj[a].add(b);blueAdj[b].add(a);}
let pc=x=>{let n=0;while(x){x&=x-1;n++}return n};let match=[];function rec(f,U,V){if(f===n){match.push({U,V});return}rec(f+1,U,V);let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m)&&pc(U)<K)rec(f+1,U|(1<<f),V|m);}rec(0,0,0);
let ob=0,vars=0,ranks=0;
function redFeasible(V,s,t){let a0=(s+1)%n===t?(s+n-1)%n:s; // removed edge a0: a0->a0+1
 let last=1;for(let off=1;off<n;off++){let i=(a0+off)%n,cur=((V>>i)&1)-last;if(cur!==0&&cur!==1)return false;last=cur;}return last+1===((V>>a0)&1);}
for(let s=0;s<n;s++)for(let t of [(s+1)%n,(s+n-1)%n]){
 let basis=new Map();function insert(col){while(col.length){let p=col.at(-1),v=basis.get(p);if(!v){basis.set(p,col);return;}col=xor(col,v);}}
 for(let {U,V} of match){if(V>>s&1)continue;for(let w=0;w<n;w++){if(w===s||V>>w&1||red(s,w)||blueAdj[s].has(w))continue;if(!redFeasible(V|(1<<s)|(1<<w),s,t))continue;
 let col=[U];for(let f of bi[w]){let [a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m)&&pc(U)<K)col.push(U|(1<<f));}insert(col.sort((a,b)=>a-b));vars++;
 }}
 let end=t===(s+1)%n?(s+n-1)%n:(s+1)%n;let target=bi[end].map(f=>1<<f).sort((a,b)=>a-b);while(target.length){let b=basis.get(target.at(-1));if(!b)break;target=xor(target,b);}if(target.length)ob++;ranks+=basis.size;
}return{n,match:match.length,ob,vars,ranks};}
let out=[];for(let tr=0;tr<120;tr++){let n=[10,12,14,16,18,20][tr%6],parts=tr%3===0?[n]:tr%3===1?[3,n-3]:n>=12?[3,3,3,n-9]:[4,n-4];let b=null;for(let k=0;k<300;k++){let a=fixture(n,parts);if(!a)continue;let S=new Set(a.map(([u,v])=>Math.min(u,v)*n+Math.max(u,v)));if(a.every(([u,v])=>{let x=(u+1)%n,y=(v+1)%n;return !S.has(Math.min(x,y)*n+Math.max(x,y))})){b=a;break;}}if(!b)continue;let k=1,r;for(k=1;k<=7;k++){r=analyze(n,b,k);if(r.ob)break;}out.push({n,parts,k,ob:r.ob,blue:b});}return out;
}
function matchingHillSrc(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function countAlt(n,blue,cap=1e9){let cnt=0,seen=0,first=null;let red1=Array(n).fill(0),nei=Array.from({length:n},()=>[]);
function check(U,V){if(!U)return;seen++;let start=0;while(start<n&&(V>>start&1))start++;let patterns=[];
if(start===n){patterns=[Array.from({length:n},(_,i)=>i%2),Array.from({length:n},(_,i)=>1-i%2)];}else{let rm=Array(n).fill(0),prev=0,ok=true;for(let k=1;k<=n;k++){let v=(start+k)%n;let cur=(V>>v&1)-prev;if(cur!==0&&cur!==1){ok=false;break;}rm[v]=cur;prev=cur;}if(ok&&prev===0)patterns=[rm];}
for(let rm of patterns){let adj=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(!rm[i]){adj[i].push((i+1)%n);adj[(i+1)%n].push(i);}for(let f=0;f<n;f++)if(U>>f&1){let[a,b]=blue[f];adj[a].push(b);adj[b].push(a);}if(adj.some(x=>x.length!==2))throw Error('deg');let vis=1,w=adj[0][0],v=0,steps=1;while(w!==0){if(vis>>w&1)throw Error('cycle');vis|=1<<w;steps++;let z=adj[w][0]===v?adj[w][1]:adj[w][0];v=w;w=z;}if(steps===n){cnt++;if(!first)first={U,rm};if(cnt>=cap)return;}}
}
function rec(f,U,V){if(cnt>=cap)return;if(f===n){check(U,V);return;}rec(f+1,U,V);let[a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))rec(f+1,U|(1<<f),V|m);}
rec(0,0,0);return{cnt,seen,first};}
let bests=[];for(let n of [12,14,16,18,20,22]){let best=1e9,bestBlue=null;for(let restart=0;restart<8;restart++){let parts=restart%3===0?[n]:restart%3===1?[3,n-3]:n>=12?[3,3,3,n-9]:[n];let blue=fixture(n,parts),cur=countAlt(n,blue).cnt;
for(let it=0;it<300;it++){let a=rnd(n),b=rnd(n);if(a===b)continue;let swap=x=>x===a?b:x===b?a:x;let cand=blue.map(([u,v])=>[swap(u),swap(v)]);if(cand.some(([u,v])=>Math.abs(u-v)===1||Math.abs(u-v)===n-1))continue;let z=countAlt(n,cand).cnt;if(z<best){best=z;bestBlue=cand.map(x=>x.slice());}if(z<=cur||(it%50<20&&rnd(100)<15&&z<=cur*1.2+1)){blue=cand;cur=z;}if(cur===0)break;}
if(best===0)break;}bests.push({n,best,blue:bestBlue});}return bests;
}

function countSuite(cases){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function countAlt(n,blue,cap=1e9){let cnt=0,seen=0,first=null,min=1e9,pc=x=>{let z=0;while(x){x&=x-1;z++;}return z;};let red1=Array(n).fill(0),nei=Array.from({length:n},()=>[]);
function check(U,V){if(!U)return;seen++;let start=0;while(start<n&&(V>>start&1))start++;let patterns=[];
if(start===n){patterns=[Array.from({length:n},(_,i)=>i%2),Array.from({length:n},(_,i)=>1-i%2)];}else{let rm=Array(n).fill(0),prev=0,ok=true;for(let k=1;k<=n;k++){let v=(start+k)%n;let cur=(V>>v&1)-prev;if(cur!==0&&cur!==1){ok=false;break;}rm[v]=cur;prev=cur;}if(ok&&prev===0)patterns=[rm];}
for(let rm of patterns){let adj=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(!rm[i]){adj[i].push((i+1)%n);adj[(i+1)%n].push(i);}for(let f=0;f<n;f++)if(U>>f&1){let[a,b]=blue[f];adj[a].push(b);adj[b].push(a);}if(adj.some(x=>x.length!==2))throw Error('deg');let vis=1,w=adj[0][0],v=0,steps=1;while(w!==0){if(vis>>w&1)throw Error('cycle');vis|=1<<w;steps++;let z=adj[w][0]===v?adj[w][1]:adj[w][0];v=w;w=z;}if(steps===n){cnt++;if(pc(U)<min){min=pc(U);first={U,rm};}if(cnt>=cap)return;}}
}
function rec(f,U,V){if(cnt>=cap)return;if(f===n){check(U,V);return;}rec(f+1,U,V);let[a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))rec(f+1,U|(1<<f),V|m);}
rec(0,0,0);return{cnt,seen,first,min};}

let out=[];for(let x of cases){let y=countAlt(x.n,x.blue);if(!y.cnt||y.min>x.k+1||y.min<3)throw Error("certificate mismatch");out.push({n:x.n,k:x.k,min:y.min,cnt:y.cnt,first:y.first});}return out;}

function randomCountSuite(){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function countAlt(n,blue,cap=1e9){let cnt=0,seen=0,first=null;let red1=Array(n).fill(0),nei=Array.from({length:n},()=>[]);
function check(U,V){if(!U)return;seen++;let start=0;while(start<n&&(V>>start&1))start++;let patterns=[];
if(start===n){patterns=[Array.from({length:n},(_,i)=>i%2),Array.from({length:n},(_,i)=>1-i%2)];}else{let rm=Array(n).fill(0),prev=0,ok=true;for(let k=1;k<=n;k++){let v=(start+k)%n;let cur=(V>>v&1)-prev;if(cur!==0&&cur!==1){ok=false;break;}rm[v]=cur;prev=cur;}if(ok&&prev===0)patterns=[rm];}
for(let rm of patterns){let adj=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(!rm[i]){adj[i].push((i+1)%n);adj[(i+1)%n].push(i);}for(let f=0;f<n;f++)if(U>>f&1){let[a,b]=blue[f];adj[a].push(b);adj[b].push(a);}if(adj.some(x=>x.length!==2))throw Error('deg');let vis=1,w=adj[0][0],v=0,steps=1;while(w!==0){if(vis>>w&1)throw Error('cycle');vis|=1<<w;steps++;let z=adj[w][0]===v?adj[w][1]:adj[w][0];v=w;w=z;}if(steps===n){cnt++;if(!first)first={U,rm};if(cnt>=cap)return;}}
}
function rec(f,U,V){if(cnt>=cap)return;if(f===n){check(U,V);return;}rec(f+1,U,V);let[a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m))rec(f+1,U|(1<<f),V|m);}
rec(0,0,0);return{cnt,seen,first};}

let r=[];for(let tr=0;tr<200;tr++){let n=7+tr%14,parts=tr%4===0?[n]:tr%4===1?[3,n-3]:tr%4===2?n>=9?[3,3,n-6]:[n]:n>=12?[3,3,3,n-9]:[n];let b=fixture(n,parts);if(b){let a=countAlt(n,b);r.push({n,parts,...a,blue:b})}}return r;}
function no2SingleSuite(cases){
let seed=910112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function fixture(n,parts){const perm=Array.from({length:n},(_,i)=>i);for(let z=0;z<5000;z++){for(let i=n-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}let blue=[],at=0,ok=true;for(let k of parts){let p=perm.slice(at,at+k);at+=k;for(let i=0;i<k;i++){let a=p[i],b=p[(i+1)%k];if(Math.abs(a-b)===1||Math.abs(a-b)===n-1){ok=false;break;}blue.push([a,b]);}if(!ok)break;}if(ok)return blue;}return null;}
function xor(a,b){let out=[],i=0,j=0;while(i<a.length||j<b.length){if(j>=b.length||(i<a.length&&a[i]<b[j]))out.push(a[i++]);else if(i>=a.length||b[j]<a[i])out.push(b[j++]);else{i++;j++;}}return out;}
function analyze(n,blue){let bi=Array.from({length:n},()=>[]),blueAdj=Array.from({length:n},()=>new Set());for(let f=0;f<n;f++){let[a,b]=blue[f];bi[a].push(f);bi[b].push(f);blueAdj[a].add(b);blueAdj[b].add(a);}
let found=new Set(),tried=0,matchings=0;let mate=Array(n).fill(-1);
function adjacent(s,w){return s===w||Math.abs(s-w)===1||Math.abs(s-w)===n-1||blueAdj[s].has(w)}
function pathPossible(s,w0){if(mate[w0]<0)return true;let start=mate[w0];if(start===s)return false;function dfs(v,seen){for(let u of [(v+1)%n,(v+n-1)%n]){if(seen>>u&1)continue;if(mate[u]<0){if(!adjacent(s,u))return true;continue;}let w=mate[u];if(seen>>w&1)continue;if(dfs(w,seen|(1<<u)|(1<<w)))return true;}return false;}return dfs(start,(1<<s)|(1<<w0)|(1<<start));}
function rec(f,V){if(f===n){matchings++;for(let s=0;s<n;s++)for(let w0 of [(s+1)%n,(s+n-1)%n]){let key=s*n+w0;if(found.has(key))continue;tried++;if(!pathPossible(s,w0))found.add(key);}return;}
rec(f+1,V);let[a,b]=blue[f],m=(1<<a)|(1<<b);if(!(V&m)){mate[a]=b;mate[b]=a;rec(f+1,V|m);mate[a]=mate[b]=-1;}}
rec(0,0);return {n,found:found.size,matchings,tried};}

return cases.map(x=>analyze(x.n,x.blue));}
const randomCounts=randomCountSuite();const raw=sheehanSupportSrc(),local=sheehanSupportLocal(),proj=sheehanMatchingSupport(),abs=sheehanAbstractSupport(),four=sheehanFourOddSrc(),odd=sheehanOddSrc(),separate=sheehanSeparatedSrc(),single=sheehanSingleDeletionSrc(),no2=no2OptSrc(),checked=countSuite(no2);const summary={literal:{graphs:raw.length,paths:raw.reduce((a,x)=>a+x.paths,0),obstructions:raw.filter(x=>x.obstruction).length,localAll:local.filter(x=>x.local===2*x.n).length,matchingLocalAll:proj.filter(x=>x.local===2*x.n).length},abstract:[abs,four,odd,separate].map(a=>({graphs:a.length,success:a.filter(x=>x.ob>0).length,allStarts:a.filter(x=>x.ob===2*x.n).length})),single:{graphs:single.length,success:single.filter(x=>x.found>0).length},randomMatchingAlternates:{graphs:randomCounts.length,min:Math.min(...randomCounts.map(x=>x.cnt)),zero:randomCounts.filter(x=>!x.cnt).length},blockCounterexamples:blockMatchCounterSrc(),no2Opt:{graphs:no2.length,certificateK:no2.reduce((a,x)=>(a[x.k]=(a[x.k]??0)+1,a),{}),actualMin:checked.reduce((a,x)=>(a[x.min]=(a[x.min]??0)+1,a),{}),directSingle:no2SingleSuite(no2).filter(x=>x.found>0).length}};console.log(JSON.stringify(summary,null,2));if(process.argv.includes("--hill"))console.log(JSON.stringify(matchingHillSrc(),null,2));
