"use strict";
const { solveBase,pumpWitnesses,elevenControl }=require("./transfer");
const {createHash}=require("node:crypto");
function emitBase(checks){
 const key=(a,b)=>a===0?b===1?0:1:2;
 let R="\nnamespace PetersenFiveBase\n"+
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.unusedSimpArgs false\n";
 const range=Array.from({length:59},(_,i)=>i+12);
 for(const n of range){
  const rows=checks.result.filter(x=>x[0]===n).sort((a,b)=>a[1]-b[1]||key(a[2],a[3])-key(b[2],b[3]));
  R+="def rows"+n+" : List Witness := ["+rows.map(([,q,a,b,w])=>"⟨"+q+","+a+","+b+',"'+w+'"⟩').join(",")+"]\n";
  R+="theorem check"+n+" : verifyOrder "+n+" rows"+n+" = true := by decide\n";
 }
 R+="def baseTable : List (Nat × List Witness) := ["+range.map(n=>"("+n+",rows"+n+")").join(",")+"]\n";
 R+="theorem all_orders : baseTable.map Prod.fst = (List.range 59).map (·+12) := by decide\n";
 R+="theorem all_base_paths : baseTable.all (fun mc => verifyOrder mc.1 mc.2) = true := by\n";
 R+="  simp only [baseTable, List.all_cons, Prod.fst, Prod.snd, "+range.map(n=>"check"+n).join(",")+", List.all_nil, Bool.true_and]\n";
 R+="#print axioms all_orders\n#print axioms all_base_paths\nend PetersenFiveBase\n";
 return R;
}
function emitPump(checks){
 let R="\nnamespace PetersenFivePump\n"+
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.unusedSimpArgs false\n";
 for(const [m,w] of checks.total){
   R+="def words"+m+" : List (List Nat) := ["+w.map(([,x])=>"["+x.split("").join(",")+"]").join(",")+"]\n";
   R+="theorem check"+m+" : test "+m+" words"+m+" = true := by decide\n";
 }
 R+="def wholeTable : List (Nat × List (List Nat)) := ["+checks.total.map(([m])=>"("+m+",words"+m+")").join(",")+"]\n";
 R+="theorem all_masks : wholeTable.map Prod.fst = List.range 64 := by decide\n";
 R+="theorem all_local_extensions : wholeTable.all (fun mc => test mc.1 mc.2) = true := by\n";
 R+="  simp only [wholeTable, List.all_cons, Prod.fst, Prod.snd, "+checks.total.map(([m])=>"check"+m).join(",")+", List.all_nil, Bool.true_and]\n";
 R+="#print axioms all_masks\n#print axioms all_local_extensions\nend PetersenFivePump\n";
 return R;
}
const opt=process.argv[2], digest=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
if(opt!=="--base-lean"){
 const v=pumpWitnesses(5,5,30);
 if(v.oldSignatures!==217||v.oldCovers!==217||v.exe!==206||v.missing!==11||
    v.alt!==3552||v.expandCovers!==237||v.total.length!==64)throw Error("pump certificate changed");
 if(opt==="--pump-lean"){process.stdout.write(emitPump(v));process.exit(0);}
 console.log("pump",JSON.stringify({oldCovers:v.oldCovers,oldSignatures:v.oldSignatures,exact:v.exe,
  exteriorDependent:v.missing,exteriorCases:v.alt,expandedCovers:v.expandCovers,sha256:digest(v.total)}));
}
const b=solveBase(5,12,70,true);
if(b.tasks!==2729||b.unresolved.length||b.result.length!==b.tasks)throw Error("base catalogue changed");
if(opt==="--base-lean"){process.stdout.write(emitBase(b));process.exit(0);}
console.log("bases",JSON.stringify({orders:[12,70],orbits:b.tasks,sha256:digest(b.result)}));
const e=elevenControl();
if(JSON.stringify(e.misses)!=="[[0,0,1],[1,0,0],[4,0,0],[5,1,1]]")throw Error("missing paths at order eleven");
console.log("n=11",JSON.stringify(e));
