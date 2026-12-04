function literal(q,ops){
 let m=q.concat(Array(9-q.length).fill(0)),x=Array(9).fill(0), p=m.map((_,j)=>j),v=0,D=0,J=0,I=0,js=jointPlans(q,safe);
 function rec(j,s){
 if(j===9){v++;let d=ops.some(op=>checkCached(x,m,op)),t=jointAccept(m,x,js);D+=d;J+=t;I+=d&&t;return}
 let prev=-1;
 for(let i of p){if((s>>i&1)||m[i]===prev)continue;prev=m[i];x[i]=j;rec(j+1,s|1<<i);}
 }
 rec(0,0);return [q,v,D,J,I,D-I];
}
const wanted=[[0,90720,63936,0,0,63936],[2,90720,80892,16200,16200,64692],[7,45360,37908,0,0,37908]];
for(let [i,...counts] of wanted){
 const u=literal(todo[i][0],todo[i][3]);
 if(u.slice(1).join()!==counts.join())throw Error(u.join());
 console.log(u);
}
