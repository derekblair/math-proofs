"use strict";
const domain = Array.from({length:256},(_,i)=>i);
const K = new Set([0,15,240,255]);
const Y = domain.filter(g=>!K.has(g));
const tau = g => (g&240)|((g&15)^(g>>4));
if (![...K].every(g=>K.has(tau(g))) || !Y.every(g=>!K.has(tau(g)))) throw Error("not tau invariant");
function fork(pv,qw) {
  const p=pv>>4,v=pv&15,q=qw>>4,w=qw&15;
  return 16*(v^q^w)+(p^w);
}
const sum=new Set();
for(const a of K)for(const b of Y){
  const z=fork(a,b);sum.add(z);sum.add(tau(z));
}
const stab=domain.filter(d=>[...sum].every(z=>sum.has(z^d)));
if(sum.size!==252||stab.length!==4)throw Error("unexpected fork");
console.log("children 4 + 252; complete fork 252; stabilizer",stab.join(","));
