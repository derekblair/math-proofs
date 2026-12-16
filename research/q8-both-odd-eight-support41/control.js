'use strict';
const a=x=>{if(!x)throw Error("exact check")},pc=x=>x.toString(2).replace(/0/g,"").length;
const g=[0];for(let j=0;j<256;j++)g.push(g.at(-1)+pc(j));const rows=[];
const req=(s,t)=>8*s-g[s+t];
for(const [s,t,exp] of [[45,45,85],[44,44,84],[43,43,85],[42,42,84]]){a(req(s,t)===exp);rows.push({s,t,exp});}
const cap=(s,c,r)=>Math.max(...[...Array(s+1).keys()].map(l=>s-l+Math.min(6*l,c)+r));
const bounds=[45,71,84,81,cap(41,42,0),82,78,68,75,71,79,cap(39,24,24)];
a(JSON.stringify(bounds)==='[45,71,84,81,76,82,78,68,75,71,79,83]');
const branch=[];
function comp(left,v=[]){if(left===0){branch.push(v);return;}for(let u=v.at(-1)??1;u<=left;u++)comp(left-u,[...v,u]);}
for(let s=42;s<=45;s++)comp(45-s);
a(JSON.stringify(branch)==='[[1,1,1],[1,2],[3],[1,1],[2],[1],[]]');
console.log(JSON.stringify({rows,bounds,branch}));
