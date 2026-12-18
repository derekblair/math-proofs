"use strict";
const fs=require("node:fs"),z=require("node:zlib"),crypto=require("node:crypto");
const J=n=>JSON.parse(fs.readFileSync(n,"utf8")), a=J("STAGE1.json"), b=J("FEEDBACK6.json"), c=J("FEEDBACK7.json"), d=J("STRUCTURAL-REPLAY.json");
const rows=t=>JSON.parse(z.gunzipSync(Buffer.from(t.extra.base64,"base64")));
const A=rows(a), R=rows(b), keys=new Map(A), tail=new Set(R.map(r=>r[0])), high=new Map(c.cert);
const M=crypto.createHash("sha256");for(const q of A)M.update(JSON.stringify(q)+"\n");
if(a.strict!==934541||a.raw!==1078332||a.other!==46740||a.attempted!==42859||a.added!==42825||a.checked!==417143||
 a.rawSHA!=="7ae38a4c52e9a368b76c94121d1c37bdc1c28fe4dbeb6201ef8c5f2a68710e27"||
 a.certSHA!=="668804edd1c5a79c3c2bdbbecdbb732a41ede31164774887af7722dfc9f30f0a"||
 a.missSHA!==M.digest("hex")||keys.size!==A.length||A.length!==34||a.attempted!==a.added+A.length||
 b.input!==A.length||b.added!==26||b.checked!==2054||b.sha!=="d1a3e97896c3a90ecdc7c8e066087f90579163a1f111b6c90dcc416627538458"||
 R.length!==8||R.length!==A.length-b.added||tail.size!==8||R.some(([k,v])=>keys.get(k)!==v))throw Error("bad fixed/small partition");
if(c.untested.length||c.scanned.join()!==R.map(r=>r[0]).join()||c.cert.length!==high.size||
 high.size!==7||c.checked!==9401||[...high].some(([k,r])=>!tail.has(k)||r.h!==7||r.h+r.L+r.R!==25||r.checked!==1343)||
 !a.properFound.every(k=>high.has(k))||a.properFound.length!==2)throw Error("bad high partition");
const miss=[...tail].filter(k=>!high.has(k));if(miss.length!==1||miss[0]!==d.id||d.maximumOppositeDegree!==3)throw Error("wrong last literal");
const base=Object.entries(a.hist).reduce((p,[b,n])=>p+(Number(b)<=25?n:0),0);
const total=base+a.added+b.added+high.size+1;
if(base!==891682||total!==a.strict)throw Error("wrong join");
console.log(JSON.stringify({strict3Universal25:total,baseline:base,fixed:a.added,actualSmall:b.added,actualSeven:high.size,structural:miss[0],
 independentVerificationComparisons:a.checked+b.checked+c.checked,previousTwoIncluded:a.properFound}));
