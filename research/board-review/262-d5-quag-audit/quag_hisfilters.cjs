const fs=require('fs');const src=fs.readFileSync('/workspace/research/board-review/d5cert/grouped-enhanced-d5-check.cjs','utf8');
function grab(name){const i=src.indexOf('function '+name+'(');let d=0,j=src.indexOf('{',i);for(let k=j;k<src.length;k++){if(src[k]==='{')d++;else if(src[k]==='}'){d--;if(d===0)return src.slice(i,k+1);}}}
var b=9,D=5;eval(src.split('\n')[1].replace(/^const /,'var ')+';'+['prop','structural','pending'].map(grab).join('\n')+';globalThis.H={prop,structural,pending};');
const own=JSON.parse(fs.readFileSync('/var/tmp/quag_tree_detail.json','utf8')).own;const c={structural:0,propInvalid:0,neither:0};const ex=[];
for(const [w,r] of own){if(H.structural(w))c.structural++;else if(!H.prop(w))c.propInvalid++;else{c.neither++;if(ex.length<5)ex.push(w);}}
console.log(JSON.stringify({own:own.length,...c,ex}));
