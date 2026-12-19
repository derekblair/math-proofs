
const n=10, V=Array.from({length:n},(_,i)=>i);
const f=[[0,7]], B=[[1,2],[3,5],[4,6],[8,9]];
const capPairs = [[0,1],[0,2],[0,3],[0,4],[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]];
const inds=(a,b)=>a*n+b;
const key=P=>P.map(([a,b])=>inds(a,b)).sort((a,b)=>a-b).join(',');
const grp=v=>v<3?0:v<6?1:2;
function* M(S){if(S.length===0){yield [];return;}
 for(let v of S.slice(1))for(let T of M(S.filter(x=>x!==S[0]&&x!==v)))yield [[S[0],v],...T];}
const mcache = new Map();
const mc = S=>{let s=S.join();if(!mcache.has(s))mcache.set(s,[...M(S)]);return mcache.get(s)};
const A=mc(V), ix=new Map(A.map((a,i)=>[key(a),i]));
const allMask=(1<<n)-1;
function conn(P,Q){
 if(!P.length)return !Q.length;const e=Array(n).fill(-1),j=Array(n).fill(-1);
 for(let [a,b] of P){e[a]=b;e[b]=a;}
 for(let [a,b] of Q){j[a]=b;j[b]=a;}
 let p=P[0][0], q=p, len=0;
 do{q=j[e[q]];if(q===-1||q===undefined)return false;len++;}while(p!==q&&len<=P.length);
 return len===P.length;
}
const O=[[],[],[],[],[]];
const groups=[[0,1,2],[3,4],[5,6],[7,8,9]];
for(let mask=0;mask<8;mask++){
 const segs=[];let s=0;
 for(let i=0;i<4;i++)if(i===3||!(mask>>i&1)){segs.push([s,i]);s=i+1;}
 let X=[[]];
 for(let [j,k] of segs){
  let pairs=j===k?groups[j].flatMap((u,i)=>groups[k].slice(i+1).map(v=>[u,v])):groups[j].flatMap(u=>groups[k].map(v=>[u,v]));
  X=X.flatMap(N=>pairs.map(p=>[...N,p]));}
 O[segs.length].push(...X);
}
function splices(P){return !!O[P.length]?.some(Q=>conn(P,Q));}
const states=[];
for(let z=0;z<allMask;z++){
 let S=V.filter(i=>z>>i&1),T=V.filter(i=>!(z>>i&1));
 if(S.length%2||S.length>4) continue;
 for(let P of mc(S))for(let Q of mc(T)){
  const plant=key(P)===key(f)&&key(Q)===key(B);
  if(!plant&&(splices(P)||splices(Q)))continue;
  states.push({P,Q,plant,z});
 }
}
states.sort((a,b)=>Number(b.plant)-Number(a.plant));
if(!states[0].plant)throw Error("lost plant");
console.log({states:states.length,dist:[0,1,2].map(i=>states.filter(s=>s.P.length===i).length)});
const ccache=new Map();
function caps(P){const k=key(P);
 if(!ccache.has(k))ccache.set(k,mc(P.flat().sort((a,b)=>a-b)).filter(Q=>conn(P,Q)));
 return ccache.get(k);
}
const rows=Array(A.length*10).fill(0n);
for(let [i,s] of states.entries()){
 let bits=1n<<BigInt(i);
 for(let L of caps(s.P))for(let R of caps(s.Q)){
  let a=ix.get(key(L.concat(R)));
  let col=A[a].map(e=>s.z>>e[0]&1);
  for(let [j,[u,v]] of capPairs.entries())if(col[u]===col[v])rows[10*a+j]^=bits;
 }
}
console.log({built:rows.length});

const checks=[1,2,4,10,12,21,30,31,32,33,41,42,50,53,60,63,71,73,80,83,90,91,93,101,102,110,113,130,151,154,161,162,164,170,173,180,182,183,184,190,193,194,200,202,203,213,223,233,240,241,243,251,252,263,280,301,310,311,312,320,330,332,334,341,342,351,353,360,361,370,371,372,373,374,380,383,390,392,393,401,402,413,420,421,422,431,452,453,460,461,462,471,472,481,482,483,490,492,501,502,510,512,513,521,522,523,524,530,531,532,540,542,551,553,560,563,580,600,601,603,611,613,620,621,622,630,631,633,640,641,642,650,652,671,672,682,690,692,710,720,751,761,821,831,882,1051,1052,1053,1054,1061,1062,1063,1070,1071,1072,1080,1081,1082,1084,1090,1091,1101,1110,1111,1120,1123,1124,1130,1141,1143,1163,1170,1171,1181,1182,1201,1203,1204,1210,1211,1212,1220,1221,1230,1231,1232,1241,1242,1244,1251,1260,1261,1263,1270,1271,1273,1274,1280,1290,1293,1313,1320,1321,1331,1332,1351,1353,1360,1362,1363,1372,1380,1381,1382,1383,1391,1393,1401,1411,1412,1420,1421,1422,1423,1430,1440,1442,1452,1461,1463,1472,1480,1502,1511,1521,1530,1531,1532,1533,1540,1541,1543,1551,1562,1563,1570,1571,1572,1573,1574,1580,1592,1601,1602,1611,1613,1622,1630,1650,1653,1660,1661,1662,1663,1670,1671,1700,1720,1750,1770,2101,2102,2104,2111,2113,2121,2134,2161,2171,2173,2174,2181,2183,2201,2202,2231,2250,2251,2252,2253,2254,2260,2261,2262,2264,2271,2272,2284,2290,2300,2313,2323,2333,2343,2352,2353,2360,2401,2403,2412,2413,2420,2421,2422,2440,2442,2452,2460,2463,2471,2472,2473,2481,2482,2483,2490,2493,2500,2501,2503,2511,2513,2530,2550,2551,2553,2561,2570,2581,2583,2591,2601,2613,2621,2623,2624,2630,2631,2632,2640,2643,2650,2651,2660,2661,2680,2711,2733,2750,2770,2800,2820,3152,3153,3154,3162,3164,3172,3183,3194,3221,3223,3231,3233,3251,3252,3281,3301,3302,3304,3311,3314,3321,3334,3343,3361,3363,3372,3383,3393,3402,3403,3450,3463,3470,3480,3482,3490,3492,3502,3521,3522,3523,3531,3532,3533,3540,3543,3550,3551,3553,3561,3563,3580,3602,3613,3620,3630,3631,3632,3633,3641,3651,3660,3671,3673,3674,3680,3681,3682,3690,3693,3700,3701,3710,3711,3730,3750,3753,3762,3763,3800,3820,3850,3870,4202,4203,4204,4213,4222,4232,4234,4242,4261,4271,4272,4274,4291,4302,4352,4353,4354,4362,4364,4372,4383,4384,4393,4413,4421,4451,4452,4453,4461,4532,4543,4561,4563,4571,4601,4602,4603,4611,4660,4663,4680,4683,4690,4693,4720,4721,4722,4723,4724,4751,4752,4761,4763,5311,5313,5403,5413,5432,5433,5461,5463,5471,5481,5611,5613,5621,5631,6462,6463,6464,6483,6484];
if (rows.length!==9450 || states.length!==11440 || checks.reduce((a,i)=>a^rows[i],0n)!==1n) throw Error("certificate mismatch");
console.log({states:states.length,rows:rows.length,witnessRows:checks.length,checksum:1});
