{
const palette = [{"ax":1,"ba":2},{"aX":1,"xa":1},{"Xa":1},{"ya":1},{"Ya":1},{"Za":1},{"ay":1,"xa":1},{"aX":1,"xa":2},{"ay":1,"xa":2},{"xa":2,"Xy":1},{"ay":1,"ba":2},{"ax":1,"ya":1},{"xa":1},{"ax":2,"ba":5,"joint":1,"Xy":1},{"ax":2,"ba":4,"xy":1},{"ay":1,"ba":4,"yx":1},{"xa":1,"yx":1},{"ax":2,"ba":5,"xy":1},{"xy":1,"ya":1},{"ay":2,"ba":5,"yx":1},{"ax":2,"ba":5,"joint":2,"Xy":1},{"aY":1,"ya":1},{"ay":2,"ba":5,"joint":2,"Yx":1},{"ax":1,"ba":4,"xy":1},{"ay":2,"ba":4,"yx":1},{"ay":2,"ba":5,"joint":1,"Yx":1},{"ax":1,"ya":2},{"ya":2,"Yx":1},{"aY":1,"ya":2},{"aY":1,"ya":3,"Yx":1},{"ax":3,"ba":9,"joint":5,"Xy":2},{"ax":5,"ba":12,"joint":4,"xy":3},{"ax":13,"ba":52,"joint":6,"xy":11,"ZX":2},{"ay":8,"ba":20,"joint":3,"yx":4},{"ay":4,"ba":9,"joint":2,"yx":2},{"ay":2,"ba":5,"joint":3,"Zx":1},{"ay":2,"ba":5,"joint":2,"Zx":1},{"ax":1,"xY":1,"ya":2},{"ax":1,"XY":1,"ya":5},{"ax":2,"xY":1,"ya":4},{"aY":2,"ya":4,"Yx":1},{"aY":1,"ya":5,"Zx":1},{"ax":1,"xY":1,"ya":3},{"xY":1,"ya":2}];

const words=[];
for(let first=1;first<=5;first++)for(let second=first+1;second<=5;second++){
 let k=0,w="b";
 for(let i=1;i<=5;i++)w+=i===first?"x":i===second?"X":"yYZ"[k++];
 words.push(w);
}
const labels="bxXyYZ";
const precedes=(w,u,v)=>w.indexOf(u)<w.indexOf(v);
const pairs=[...labels].flatMap(u=>[...labels].filter(v=>u!==v).map(v=>u+v));
const states=new Map();
for(let mask=1;mask<(1<<words.length);mask++){
 const sample=words.filter((_,i)=>mask>>i&1);
 const relations=pairs.filter(([u,v])=>sample.every(w=>precedes(w,u,v)));
 states.set(relations.join(),{relations,roster:words.filter(w=>relations.every(([u,v])=>precedes(w,u,v)))});
}
const split=Array.from({length:64},(_,bits)=>Array.from({length:6},(_,i)=>i).filter(i=>bits>>i&1));
const stats={shapes:0,majorityOrders:0,rawNonzeroRays:0,integerInequalityChecks:0};
for(const {relations,roster} of states.values()){
 const masks=Array.from({length:63},(_,i)=>i+1).filter(mask=>relations.every(([u,v])=>!(mask&(1<<labels.indexOf(u)))||!!(mask&(1<<labels.indexOf(v)))));
 const sumsToCheck=[...new Set(palette.flatMap(Object.keys).filter(k=>k!=="joint"))].map(s=>[s,...s]);
 const orders=roster.flatMap(w=>Array.from({length:6},(_,i)=>w.slice(0,i+1)+"a"+w.slice(i+1)));
 const good=palette.map(()=>true);
 function check(gates){
  let n=0n,heads=0n,xBefore=0n,yBefore=0n;
  const counts=Object.fromEntries(sumsToCheck.map(([k])=>[k,0n]));
  for(const w of roster)for(const d of split){
   if(d.length!==gates.length)continue;
   const ends=[...d,6];
   if(d.some((start,i)=>[...w.slice(start,ends[i+1])].some(c=>!(gates[i]&(1<<labels.indexOf(c))))))continue;
   for(let cut=0;cut<=(d[0]??6);cut++){
    const r=w.slice(0,cut)+"a"+w.slice(cut);
    n++;
    const x=precedes(r,"a","x"),y=precedes(r,"a","y");
    if(x)xBefore++;
    if(y)yBefore++;
    if(x&&y)heads++;
    for(const [k,u,v] of sumsToCheck)if(precedes(r,u,v))counts[k]++;
   }
  }
  if(!n)return;
  stats.rawNonzeroRays++;
  for(let i=0;i<palette.length;i++){
   if(!good[i])continue;
   const r=palette[i];
   let z=0n;
   for(const [key,wt] of Object.entries(r)){
    const term=key==="joint"?9n*heads+4n*n-6n*(xBefore+yBefore):12n*counts[key]-(key==="ba"?9n:8n)*n;
    z+=BigInt(wt)*term;
   }
   const strict=Object.keys(r).some(key=>key!=="ba"&&key!=="joint");
   if(strict?z>0n:z>=0n)good[i]=false;
   stats.integerInequalityChecks++;
  }
 }
 function nested(gates,prev){
  check(gates);
  if(gates.length<6)for(const mask of masks)if((mask&prev)===mask)nested([...gates,mask],mask);
 }
 nested([],63);
 for(const w of orders.filter(w=>w[1]!=="a")){
  if(!palette.some((weights,i)=>good[i]&&!weights.ba&&Object.keys(weights).every(k=>k==="joint"?precedes(w,"a","x")&&precedes(w,"a","y"):precedes(w,k[0],k[1]))))throw Error("missing certificate "+relations.join()+" "+w);
 }
 stats.shapes++;stats.majorityOrders+=orders.length;
}
if(stats.shapes!==50||stats.majorityOrders!==1050)throw Error("incorrect coverage");


console.log(JSON.stringify(stats));
}
{
'use strict'; 
const labels="bxXyYZ";const before=(w,a,b)=>w.indexOf(a)<w.indexOf(b);
const words=["bxXyYZ","bxyXYZ","bxyYXZ","bxyYZX","byxXYZ","byxYXZ","byxYZX","byYxXZ","byYxZX","byYZxX"];
const cuts=Array.from({length:64},(_,u)=>Array.from({length:6},(_,i)=>i).filter(i=>u&(1<<i)));
function getRays(rel) {
 const rs=rel.split(','), ws=words.filter(w=>rs.every(([u,v])=>before(w,u,v)));
 const G=Array.from({length:63},(_,i)=>i+1).filter(m=>rs.every(([u,v])=>!(m&(1<<labels.indexOf(u)))||!!(m&(1<<labels.indexOf(v))))),out=new Map();
 const cand=ws.flatMap(w=>cuts.map(d=>{let E=[...d,6];return [d.map((a,i)=>[...w.slice(a,E[i+1])].reduce((s,c)=>s|1<<labels.indexOf(c),0)),
   Array.from({length:(d[0]??6)+1},(_,k)=>w.slice(0,k)+"a"+w.slice(k))]}));
 const groups=Array.from({length:7},(_,i)=>cand.filter(([d])=>d.length===i));
 function go(cs,gates,k){
  if(!k){const map={};let N=0;for(const [,W] of cs)for(const w of W){map[w]=(map[w]||0)+1;N++}
   const v=Object.entries(map).sort((a,b)=>a[0].localeCompare(b[0])); if(N)out.set(JSON.stringify(v),{N,v});return;}
  for(const g of gates){const x=cs.filter(([d])=>(d[d.length-k]&g)===d[d.length-k]);if(x.length)go(x,gates.filter(h=>(h&g)===h),k-1)}
 }
 groups.forEach((cs,k)=>go(cs,G,k));return [...out.values()];
}
function count(vec, p){let c=0;for(const [word,k] of vec.v)if(p(word))c+=k;return c;}


const weights=[[1,"baxXyYZ",[[[],[["m_ax",166666700]]]]],[2,"baxyXYZ",[[[],[["m_ax",166666700]]]]],[3,"baxXyYZ",[[[],[["m_ax",166666700]]]]],[3,"baxyXYZ",[[[],[["m_ax",166666700]]]]],[4,"baxyYXZ",[[[],[["m_ax",166666700]]]]],[6,"baxyXYZ",[[[],[["m_ax",166666700]]]]],[6,"baxyYXZ",[[[],[["m_ax",166666700]]]]],[7,"baxXyYZ",[[[],[["m_ax",166666700]]]]],[7,"baxyXYZ",[[[],[["m_ax",166666700]]]]],[7,"baxyYXZ",[[[],[["m_ax",166666700]]]]],[8,"baxyYZX",[[[],[["m_ax",166666700]]]]],[12,"baxyYXZ",[[[],[["m_ax",166666700]]]]],[12,"baxyYZX",[[[],[["m_ax",166666700]]]]],[14,"baxyXYZ",[[[],[["m_ax",166666700]]]]],[14,"baxyYXZ",[[[],[["m_ax",166666700]]]]],[14,"baxyYZX",[[[],[["m_ax",166666700]]]]],[15,"baxXyYZ",[[[],[["m_ax",166666700]]]]],[15,"baxyXYZ",[[[],[["m_ax",166666700]]]]],[15,"baxyYXZ",[[[],[["m_ax",166666700]]]]],[15,"baxyYZX",[[[],[["m_ax",166666700]]]]],[16,"bayxXYZ",[[[],[["m_ay",166666700]]]]],[18,"baxyXYZ",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[18,"bayxXYZ",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[19,"baxXyYZ",[[[],[["m_ax",142857100],["m_Xy",47619050],["s_axy",23809520]]]]],[19,"baxyXYZ",[[[],[["m_ax",139455800],["m_xy",46485260],["m_yX",4535147]]]]],[19,"bayxXYZ",[[[],[["m_ay",97701150],["m_yx",60344830]]]]],[32,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[36,"baxyYXZ",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[36,"bayxYXZ",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[48,"bayxXYZ",[[[],[["m_ay",166666700]]]]],[48,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[54,"baxyXYZ",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[54,"baxyYXZ",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[54,"bayxXYZ",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[54,"bayxYXZ",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[55,"baxXyYZ",[[[],[["m_ax",139705900],["m_Xy",46568630],["s_axy",26960780]]]]],[55,"baxyXYZ",[[[],[["m_ax",137077300],["m_xy",45893720],["m_yX",4830918],["s_axY",603865]]]]],[55,"baxyYXZ",[[[],[["m_ax",133333300],["m_xy",44444440],["m_yX",1984127],["m_YX",3571429]]]]],[55,"bayxXYZ",[[[],[["m_ay",100340100],["m_yx",61224490]]]]],[55,"bayxYXZ",[[[],[["m_ay",100340100],["m_yx",61224490]]]]],[64,"bayxYZX",[[[],[["m_ay",166666700]]]]],[72,"baxyYZX",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[72,"bayxYZX",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[96,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[96,"bayxYZX",[[[],[["m_ay",166666700]]]]],[108,"baxyYXZ",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[108,"baxyYZX",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[108,"bayxYXZ",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[108,"bayxYZX",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[112,"bayxXYZ",[[[],[["m_ay",166666700]]]]],[112,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[112,"bayxYZX",[[[],[["m_ay",166666700]]]]],[126,"baxyXYZ",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[126,"baxyYXZ",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[126,"baxyYZX",[[[],[["m_ax",133333300],["m_xy",44444440]]]]],[126,"bayxXYZ",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[126,"bayxYXZ",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[126,"bayxYZX",[[[],[["m_ay",133333300],["m_yx",44444440]]]]],[127,"baxXyYZ",[[[],[["m_ax",138461500],["m_Xy",46153850],["s_axy",28205130]]]]],[127,"baxyXYZ",[[[],[["m_ax",136300900],["m_xy",45893720],["m_yX",4830918],["s_axY",1035197],["s_axZ",345066]]]]],[127,"baxyYXZ",[[[],[["m_ax",133333300],["m_xy",44444440],["m_yX",1984127],["m_YX",3571429]]]]],[127,"baxyYZX",[[[],[["m_ax",133333300],["m_xy",44444440],["m_yX",1984127],["m_YX",3571429]]]]],[127,"bayxXYZ",[[[],[["m_ay",101449300],["m_yx",61594200]]]]],[127,"bayxYXZ",[[[],[["m_ay",101449300],["m_yx",61594200]]]]],[127,"bayxYZX",[[[],[["m_ay",101156100],["m_yx",60533080],["m_ZX",963391]]]]],[128,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[160,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[160,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[164,"baxyYXZ",[[[],[["m_ax",97701150],["m_xy",60344830]]]]],[164,"bayxYXZ",[[[],[["m_ay",139455800],["m_yx",46485260],["m_xY",4535147]]]]],[164,"bayYxXZ",[[[],[["m_ay",142857100],["m_Yx",47619050],["s_ayx",23809520]]]]],[176,"bayxXYZ",[[[],[["m_ay",166666700]]]]],[176,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[176,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[182,"baxyXYZ",[[[],[["m_ax",100340100],["m_xy",61224490]]]]],[182,"baxyYXZ",[[[],[["m_ax",100340100],["m_xy",61224490]]]]],[182,"bayxXYZ",[[[],[["m_ay",133333300],["m_yx",44444440],["m_xY",1984127],["m_XY",3571429]]]]],[182,"bayxYXZ",[[[],[["m_ay",137077300],["m_yx",45893720],["m_xY",4830918],["s_ayX",603865]]]]],[182,"bayYxXZ",[[[],[["m_ay",139705900],["m_Yx",46568630],["s_ayx",26960780]]]]],[183,"baxXyYZ",[[[],[["m_ax",127536200],["m_Xy",63768120],["s_axy",39130430]]]]],[183,"baxyXYZ",[[[],[["m_ax",145214500],["m_xy",72607260],["s_axy",21452150]]]]],[183,"baxyYXZ",[[[],[["m_ax",96774190],["m_xy",60035840],["m_YX",11648750]]]]],[183,"bayxXYZ",[[[],[["m_ay",96774190],["m_yx",60035840],["m_XY",11648750]]]]],[183,"bayxYXZ",[[[],[["m_ay",145214500],["m_yx",72607260],["s_ayx",21452150]]]]],[183,"bayYxXZ",[[[],[["m_ay",127536200],["m_Yx",63768120],["s_ayx",39130430]]]]],[256,"bayYxZX",[[[],[["m_ay",166666700]]]]],[320,"bayxYZX",[[[],[["m_ay",166666700]]]]],[320,"bayYxZX",[[[],[["m_ay",166666700]]]]],[328,"baxyYZX",[[[],[["m_ax",97701150],["m_xy",60344830]]]]],[328,"bayxYZX",[[[],[["m_ay",139455800],["m_yx",46485260],["m_xY",4535147]]]]],[328,"bayYxZX",[[[],[["m_ay",142857100],["m_Yx",47619050],["s_ayx",23809520]]]]],[384,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[384,"bayYxZX",[[[],[["m_ay",166666700]]]]],[480,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[480,"bayxYZX",[[[],[["m_ay",166666700]]]]],[480,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[480,"bayYxZX",[[[],[["m_ay",166666700]]]]],[492,"baxyYXZ",[[[],[["m_ax",97701150],["m_xy",60344830]]]]],[492,"baxyYZX",[[[],[["m_ax",97701150],["m_xy",60344830]]]]],[492,"bayxYXZ",[[[],[["m_ay",139455800],["m_yx",46485260],["m_xY",4535147]]]]],[492,"bayxYZX",[[[],[["m_ay",139455800],["m_yx",46485260],["m_xY",4535147]]]]],[492,"bayYxXZ",[[[],[["m_ay",142857100],["m_Yx",47619050],["s_ayx",23809520]]]]],[492,"bayYxZX",[[[],[["m_ay",142857100],["m_Yx",47619050],["s_ayx",23809520]]]]],[496,"bayxXYZ",[[[],[["m_ay",166666700]]]]],[496,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[496,"bayxYZX",[[[],[["m_ay",166666700]]]]],[496,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[496,"bayYxZX",[[[],[["m_ay",166666700]]]]],[510,"baxyXYZ",[[[],[["m_ax",98188410],["m_xy",56159420],["m_XY",4347826]]]]],[510,"baxyYXZ",[[[],[["m_ax",99358970],["m_xy",60897440]]]]],[510,"baxyYZX",[[[],[["m_ax",99358970],["m_xy",60897440]]]]],[510,"bayxXYZ",[[[],[["m_ay",133333300],["m_yx",44444440],["m_xY",1984127],["m_XY",3571429]]]]],[510,"bayxYXZ",[[[],[["m_ay",137963000],["m_yx",46296300],["m_xY",4629630],["s_ayX",925926]]]]],[510,"bayxYZX",[[[],[["m_ay",137963000],["m_yx",46296300],["m_xY",4629630],["s_ayX",925926]]]]],[510,"bayYxXZ",[[[],[["m_ay",140845100],["m_Yx",46948360],["s_ayx",25821600]]]]],[510,"bayYxZX",[[[],[["m_ay",140845100],["m_Yx",46948360],["s_ayx",25821600]]]]],[511,"baxXyYZ",[[[],[["m_ax",126436800],["m_Xy",63218390],["s_axy",40229890]]]]],[511,"baxyXYZ",[[[],[["m_ax",143034800],["m_xy",72139300],["s_axy",21558870],["s_axY",1658375],["s_axZ",414594]]]]],[511,"baxyYXZ",[[[],[["m_ax",97130240],["m_xy",60154530],["m_YX",11589400]]]]],[511,"baxyYZX",[[[],[["m_ax",114849700],["m_xy",64154330],["m_ZX",6729475],["s_axy",11440110]]]]],[511,"bayxXYZ",[[[],[["m_ay",96354170],["m_yx",59895830],["m_XY",11718750]]]]],[511,"bayxYXZ",[[[],[["m_ay",145299100],["m_yx",73426570],["s_ayx",18259520],["s_ayX",3108003]]]]],[511,"bayxYZX",[[[],[["m_ay",132011800],["m_yx",52287580],["m_ZX",19931050],["s_ayx",9803922],["s_ayX",24850970]]]]],[511,"bayYxXZ",[[[],[["m_ay",128655000],["m_Yx",64327490],["s_ayx",38011700]]]]],[511,"bayYxZX",[[[],[["m_ay",128655000],["m_Yx",64327490],["s_ayx",38011700]]]]],[512,"bayYZxX",[[[],[["m_ay",166666700]]]]],[768,"bayYxZX",[[[],[["m_ay",166666700]]]]],[768,"bayYZxX",[[[],[["m_ay",166666700]]]]],[832,"bayxYZX",[[[],[["m_ay",166666700]]]]],[832,"bayYxZX",[[[],[["m_ay",166666700]]]]],[832,"bayYZxX",[[[],[["m_ay",166666700]]]]],[840,"baxyYZX",[[[],[["m_ax",72380950],["m_xy",68571430]]]]],[840,"bayxYZX",[[[],[["m_ay",158536600],["m_yx",52845530],["s_ayx",8130081]]]]],[840,"bayYxZX",[[[],[["m_ay",146067400],["m_Yx",48689140],["s_ayx",20599250]]]]],[840,"bayYZxX",[[[],[["m_ay",135416700],["m_Zx",45138890],["s_ayx",31250000]]]]],[896,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[896,"bayYxZX",[[[],[["m_ay",166666700]]]]],[896,"bayYZxX",[[[],[["m_ay",166666700]]]]],[992,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[992,"bayxYZX",[[[],[["m_ay",166666700]]]]],[992,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[992,"bayYxZX",[[[],[["m_ay",166666700]]]]],[992,"bayYZxX",[[[],[["m_ay",166666700]]]]],[1004,"baxyYXZ",[[[],[["m_ax",72916670],["m_xy",68750000]]]]],[1004,"baxyYZX",[[[],[["m_ax",72916670],["m_xy",68750000]]]]],[1004,"bayxYXZ",[[[],[["m_ay",157894700],["m_yx",52631580],["s_ayx",8771930]]]]],[1004,"bayxYZX",[[[],[["m_ay",157894700],["m_yx",52631580],["s_ayx",8771930]]]]],[1004,"bayYxXZ",[[[],[["m_ay",144578300],["m_Yx",48192770],["s_ayx",22088350]]]]],[1004,"bayYxZX",[[[],[["m_ay",144578300],["m_Yx",48192770],["s_ayx",22088350]]]]],[1004,"bayYZxX",[[[],[["m_ay",133333300],["m_Zx",44444440],["s_ayx",33333330]]]]],[1008,"bayxXYZ",[[[],[["m_ay",166666700]]]]],[1008,"bayxYXZ",[[[],[["m_ay",166666700]]]]],[1008,"bayxYZX",[[[],[["m_ay",166666700]]]]],[1008,"bayYxXZ",[[[],[["m_ay",166666700]]]]],[1008,"bayYxZX",[[[],[["m_ay",166666700]]]]],[1008,"bayYZxX",[[[],[["m_ay",166666700]]]]],[1022,"baxyXYZ",[[[],[["m_ax",74829930],["m_xy",63945580],["m_XY",5442177]]]]],[1022,"baxyYXZ",[[[],[["m_ax",76190480],["m_xy",69841270]]]]],[1022,"baxyYZX",[[[],[["m_ax",76190480],["m_xy",69841270]]]]],[1022,"bayxXYZ",[[[],[["m_ay",147132200],["m_yx",49044060],["m_XY",3325021],["s_ayx",7065669]]]]],[1022,"bayxYXZ",[[[],[["m_ay",155701800],["m_yx",52631580],["s_ayx",8771930],["s_ayX",2192982]]]]],[1022,"bayxYZX",[[[],[["m_ay",155701800],["m_yx",52631580],["s_ayx",8771930],["s_ayX",2192982]]]]],[1022,"bayYxXZ",[[[],[["m_ay",141369000],["m_Yx",47619050],["s_ayx",23809520],["s_ayX",1488095]]]]],[1022,"bayYxZX",[[[],[["m_ay",141369000],["m_Yx",47619050],["s_ayx",23809520],["s_ayX",1488095]]]]],[1022,"bayYZxX",[[[],[["m_ay",133891200],["m_Zx",44630400],["s_ayx",32775450]]]]],[1023,"baxXyYZ",[[[],[["m_ax",119291100],["m_Xy",71574640],["s_axy",47375600]]]]],[1023,"baxyXYZ",[[[[0,1,2,0,1,4,1,4,0]],[["m_ax",133333300],["t_0",100000000]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,0]],[["m_ax",129629600],["t_1",55555560]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,2,4,1,6,0]],[["m_ax",135194000],["m_xy",53192220],["m_yX",639545],["m_XY",603276],["s_axy",7692872],["s_axY",4816130],["s_axZ",2412699],["t_1",3837268],["t_2",41978340]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,2,4,1,6,1]],[["m_ax",129855200],["m_xy",52925670],["m_yX",2450445],["m_XY",34692540],["s_axy",7889645],["s_axY",19120000],["t_2",29405340]]]]],[1023,"baxyYXZ",[[[[0,1,2,0,1,4,1,4,0]],[["m_ax",133333300],["t_0",100000000]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,0]],[["m_ax",129629600],["t_1",55555560]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,1,4,3,10,0]],[["m_ax",128205100],["t_2",38461540]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,1,4,3,10,1],[0,1,2,0,1,3,2,9,0]],[["m_ax",119917300],["m_YX",1072058],["s_axy",1059295],["t_2",4288230],["t_3",62102760]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,1,4,3,10,1],[0,1,2,0,1,3,2,9,1]],[["m_ax",134725000],["m_xy",88356030],["m_YX",2527848],["s_axy",18194770],["s_axZ",3635521],["t_2",3748515],["t_3",9544316]]]]],[1023,"baxyYZX",[[[[0,1,2,0,1,4,1,4,0]],[["m_ax",133333300],["t_0",100000000]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,0]],[["m_ax",129629600],["t_1",55555560]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,1,3,1,5,0]],[["m_ax",122921200],["m_ZX",973358],["s_axy",1807664],["t_1",5840147],["t_2",114133200]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,1,3,1,5,1],[0,1,2,0,1,4,3,10,0]],[["m_ax",128205100],["t_3",38461540]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,1,3,1,5,1],[0,1,2,0,1,4,3,10,1],[0,1,2,0,1,3,2,9,0]],[["m_ax",120282800],["m_xy",2770350],["m_ZX",1467872],["t_2",14711800],["t_3",967555],["t_4",60768530]]],[[[0,1,2,0,1,4,1,4,1],[0,1,2,0,1,4,2,7,1],[0,1,2,0,1,3,1,5,1],[0,1,2,0,1,4,3,10,1],[0,1,2,0,1,3,2,9,1]],[["m_ax",135268800],["m_xy",87346580],["m_ZX",2258206],["s_axy",19629990],["s_axY",1642106],["s_axZ",1092930],["t_3",3524119],["t_4",8263061]]]]],[1023,"bayxXYZ",[[[],[["m_ay",145546100],["m_yx",73976800],["s_ayx",16305540],["s_ayX",4815058]]]]],[1023,"bayxYXZ",[[[],[["m_ay",145546100],["m_yx",73976800],["s_ayx",16305540],["s_ayX",4815058]]]]],[1023,"bayxYZX",[[[],[["m_ay",133148700],["m_yx",52631580],["m_ZX",20129270],["s_ayx",8771930],["s_ayX",24746080]]]]],[1023,"bayYxXZ",[[[],[["m_ay",130267100],["m_Yx",65181760],["s_ayx",36206730],["s_ayX",192845]]]]],[1023,"bayYxZX",[[[],[["m_ay",130267100],["m_Yx",65181760],["s_ayx",36206730],["s_ayX",192845]]]]],[1023,"bayYZxX",[[[],[["m_ay",120898100],["m_Zx",60449050],["s_ayx",45768570]]]]]];
const Nscale=1000000000n, cutoff=252500000n;
const flows=new Map();let checks=0, least=null,leaves=0, splits=0; 
function cover(tree){
 if(tree.length===1&&tree[0].length===0)return true;
 if(!tree.length||tree.some(t=>!t.length))return false;
 const b=tree[0][0].slice(0,8), J=JSON.stringify(b);
 if(b.length!==8||b.some(k=>!Number.isSafeInteger(k)||k<0)||!(b[0]<b[1]&&b[1]<b[2]&&b[2]<=3&&b[3]<b[4]&&b[4]<b[5]&&b[5]<=4&&b[7]>0))return false;
 if(tree.some(t=>JSON.stringify(t[0].slice(0,8))!==J||(t[0][8]!==0&&t[0][8]!==1)))return false;
 splits++;
 return [0,1].every(x=>cover(tree.filter(t=>t[0][8]===x).map(t=>t.slice(1))));
}
function rank(w,xs){return [...xs].reduce((s,x)=>s+ +before(w,x,"a"),0)}
function cell(z,a,b,c,d){return count(z,w=>{const x=rank(w,"xX"),y=rank(w,"yYZ");return a<=x&&x<b&&c<=y&&y<d;});}
for(const [mask,ord,tree] of weights){
 if(!tree.length||!cover(tree.map(([path])=>path)))throw Error("incomplete split tree");
 if(!flows.has(mask)){
  const W=words.filter((_,i)=>mask&(1<<i)); const rel=[...labels].flatMap(x=>[...labels].filter(y=>x!==y&&W.every(w=>before(w,x,y))).map(y=>x+y)).join(",");
  flows.set(mask,getRays(rel));
 }
 for(const [path,row] of tree){
  leaves++;
  const ops=row.map(([key,v])=>{
    if(!Number.isSafeInteger(v)||v<=0)throw Error("sign");
    const c=BigInt(v), s=key.slice(2);
    if(key.startsWith("m_")){
     const [x,y]=s;if(!before(ord,x,y))throw Error("majority");
     return z=>c*BigInt(3*count(z,w=>before(w,x,y))-2*z.N)
    }
    if(key.startsWith("t_")){
     const r=path[Number(s)];if(!r)throw Error("empty branch");
     const [a,b,f,d,e,g,num,den,side]=r;
     return z=>c*BigInt(side===0?num*cell(z,a,b,d,e)-den*cell(z,a,b,e,g):den*cell(z,b,f,e,g)-num*cell(z,b,f,d,e));
    }
    const [a,b,d]=s, bx=before(ord,a,b),by=before(ord,a,d);
    if(!key.startsWith("s_")||bx!==by||new Set(s).size!==3)throw Error("anchor");
    const x=bx?w=>before(w,a,b):w=>before(w,b,a),y=bx?w=>before(w,a,d):w=>before(w,d,a);
    return z=>c*BigInt(9*count(z,w=>x(w)&&y(w))+4*z.N-6*(count(z,x)+count(z,y)))
  });
  for(const z of flows.get(mask)){
   const val=Nscale*BigInt(count(z,w=>before(w,"a","b")))-cutoff*BigInt(z.N)-ops.reduce((s,f)=>s+f(z),0n);
   if(val<=0)throw Error(JSON.stringify([mask,ord,z,String(val)]));
   if(least===null||val<least)least=val;
   checks++;
  }
 }
}
const masks=[...flows.keys()];
const closure=new Set();
for(let m=1;m<1024;m++){
 const W=words.filter((_,i)=>m&(1<<i));const rel=[...labels].flatMap(x=>[...labels].filter(y=>x!==y&&W.every(w=>before(w,x,y))).map(y=>x+y));
 closure.add(words.reduce((s,w,i)=>s+(rel.every(([x,y])=>before(w,x,y))?1<<i:0),0));
}
if(weights.length!==175||masks.length!==50||new Set(weights.map(([m,w])=>m+":"+w)).size!==175||closure.size!==50||masks.some(m=>!closure.has(m)))throw Error("coverage");
if(masks.some(m=>words.some((w,i)=>(m&(1<<i))&&!weights.some(([k,s])=>k===m&&s===w[0]+"a"+w.slice(1)))))throw Error("roster hole");
console.log(JSON.stringify({orders:weights.length,shapes:masks.length,leaves,splits,checks,minNumerator:String(least)}));
}


{

function list(pre, allowed, visit){
 const w=[];
 function go(used){
  if(used===allowed){visit(w);return;}
  for(let x=0;x<pre.length;x++){
   const b=1<<x;
   if((allowed&b)&&!(used&b)&&!(pre[x]&allowed&~used)){
    w.push(x);go(used|b);w.pop();
   }
  }
 }
 go(0);
}
let seed=20261205;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n);}
function increment(map,key){map.set(key,(map.get(key)??0)+1);}
const out={fixtures:0,literal:0,cohorts:0,positiveSlots:0};
for(let rep=0;rep<310;rep++){
 const p=1+rng(3),q=1+rng(3),m=1+p+q,a=m,k=rng(6),n=m+1+k;
 const pre=[0];for(let i=1;i<=p;i++)pre.push((1<<i)-1);
 for(let i=p+1;i<m;i++)pre.push(((1<<i)-(1<<(p+1)))|1);
 for(let i=1;i<m;i++)for(let j=1;j<i;j++)if(rng(7)===0)pre[i]|=1<<j;
 pre.push(0);
 for(let j=m+1;j<n;j++){
  let s=1<<a;
  for(let i=0;i<j;i++)if(rng(4)===0)s|=1<<i;
  pre.push(s);
 }
 for(let i=0;i<n;i++)for(let j=i-1;j>=0;j--)if(pre[i]>>j&1)pre[i]|=pre[j];
 const all=(1<<n)-1,S=(1<<m)-1,Q=all^S^(1<<a);
 const counts=new Map(), other=new Map();
 list(pre,all,w=>{increment(counts,w.filter(z=>z<=a).join(","));out.literal++;});
 list(pre,Q,v=>{
  const U=[S];
  for(const z of v)U.push(U.at(-1)&~pre[z]);
  for(let mask=0;mask<1<<k;mask++){
   const gates=U.filter((_,i)=>i&&mask>>(i-1)&1);
   if(gates.some(u=>!u)||gates.length>m)continue;
   out.cohorts++;
   list(pre,S,w=>{
    for(let z=0;z<=m-gates.length;z++){
     function fill(i,j){
      if(i===gates.length){
       if(j<m)return;
       for(let cut=0;cut<=z;cut++)increment(other,[...w.slice(0,cut),a,...w.slice(cut)].join(","));
       out.positiveSlots+=gates.length;
       return;
      }
      for(let end=j;end<m;end++){
       if(!(gates[i]>>w[end]&1))break;
       fill(i+1,end+1);
      }
     }
     fill(0,z);
    }
   });
  }
 });
 if(counts.size!==other.size||[...counts].some(([key,ct])=>other.get(key)!==ct))throw Error("counts differ");
 out.fixtures++;
}

console.log(out);
}
