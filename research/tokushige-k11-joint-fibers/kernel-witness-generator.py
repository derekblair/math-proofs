BASE="import Init.Omega\nnamespace TokushigeResidue\ndef places : List Nat := [0,1,2,3,4,5,6,7,8]\ndef colors : List Nat := [0,1,2]\ndef digit (x i : Nat) : Nat := x / (3^i) % 3\ndef active (r : Nat) : List (Nat × Nat) :=\n  (places.map (fun i => (i,digit r i))).filter (fun e => e.2 != 0)\ndef signature (row i : Nat) : Nat := if row == 0 then 0 else if row == 1 then i / 3 else i % 3\ndef terms (row col : Nat) (slots : List (Nat × Nat × Nat)) : Nat :=\n  slots.foldl (fun acc (i,d,p) =>\n    acc + ((List.range d).filter (fun k => (p+k+3-signature row i)%3 == col)).length) 0\ndef good (tight : Bool) (h : Nat) (slots : List (Nat × Nat × Nat)) : Bool :=\n  colors.all (fun row => colors.all (fun col =>\n    let t := if row == 2 && !tight then 2 else 1\n    let x := terms row col slots\n    decide (h+1 ≤ x+t) && decide (x ≤ h+t)))\ndef search (tight : Bool) (h : Nat) (pending : List (Nat × Nat))\n    (slots : List (Nat × Nat × Nat)) : Bool :=\n  match pending with\n  | [] => good tight h slots\n  | (i,d)::rest => colors.any (fun p => search tight h rest ((i,d,p)::slots))\ndef exceptions : List Nat :=\n  [60,180,488,828,900,1476,1548,1620,2432,2674,4376,4618,4860,6594,6618,13128,13152,13176]\ndef check (r : Nat) : Bool :=\n  let xs := active r\n  let n := xs.foldl (fun h e => h+e.2) 0\n  if n%3 == 1 then\n    let h := (n-1)/3\n    search false h xs [] && (search true h xs [] == !exceptions.contains r)\n  else !exceptions.contains r\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\ndef shard (q : Nat) : Bool := (List.range 81).all (fun i => check (81*q+i))\n\ndef planned : List (Nat × Nat) → List (Nat × Nat × Nat) → Prop\n  | [], [] => True\n  | (i,d)::xs, (j,e,p)::ys => i=j ∧ d=e ∧ p<3 ∧ planned xs ys\n  | _, _ => False\ntheorem search_spec (t : Bool) (h : Nat) (todo : List (Nat × Nat))\n    (old : List (Nat × Nat × Nat)) :\n    search t h todo old = true ↔\n      ∃ out, planned todo out ∧ good t h (out.reverse ++ old)=true := by\n  induction todo generalizing old with\n  | nil =>\n      constructor\n      · intro hg\n        exact ⟨[], trivial, hg⟩\n      · rintro ⟨out, hp, hg⟩\n        cases out with\n        | nil => exact hg\n        | cons a rest => contradiction\n  | cons a rest ih =>\n      rcases a with ⟨i,d⟩\n      constructor\n      · intro ht\n        change colors.any (fun p => search t h rest ((i,d,p)::old)) = true at ht\n        rcases List.any_eq_true.mp ht with ⟨p,hp,hs⟩\n        have hp' : p<3 := by\n          simp [colors] at hp\n          omega\n        obtain ⟨out, ho, hg⟩ := (ih _).mp hs\n        exact ⟨(i,d,p)::out, ⟨rfl,rfl,hp',ho⟩,\n          by simpa [List.reverse_cons,List.append_assoc] using hg⟩\n      · rintro ⟨out, hp, hg⟩\n        cases out with\n        | nil => contradiction\n        | cons a ys =>\n          rcases a with ⟨j,e,p⟩\n          rcases hp with ⟨rfl,rfl,hp,ho⟩\n          change colors.any (fun p => search t h rest ((i,d,p)::old)) = true\n          apply List.any_eq_true.mpr\n          refine ⟨p, ?_, (ih _).mpr ⟨ys,ho,?_⟩⟩\n          · simp [colors]; omega\n          · simpa [List.reverse_cons,List.append_assoc] using hg\n#print axioms search_spec\n\ndef planFrom (w : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat × Nat) :=\n  xs.map (fun (i,d) => (i,d,digit w i))\ntheorem planFrom_spec (w : Nat) (xs : List (Nat × Nat)) : planned xs (planFrom w xs) := by\n  induction xs with\n  | nil => trivial\n  | cons a rest ih =>\n    rcases a with ⟨i,d⟩\n    exact ⟨rfl,rfl,Nat.mod_lt _ (by decide),ih⟩\ntheorem givesSearch (t : Bool) (h : Nat) (xs : List (Nat × Nat)) (w : Nat)\n    (H : good t h (planFrom w xs).reverse = true) :\n    search t h xs [] = true := by\n  apply (search_spec t h xs []).mpr\n  exact ⟨planFrom w xs,planFrom_spec _ _,by simpa using H⟩\ndef fast (r w z : Nat) : Bool :=\n  let xs := active r\n  let n := xs.foldl (fun h e => h+e.2) 0\n  if n%3 == 1 then\n    let h := (n-1)/3\n    good false h (planFrom w xs).reverse &&\n      (if exceptions.contains r then !search true h xs [] else good true h (planFrom z xs).reverse)\n  else !exceptions.contains r\ntheorem fast_sound (r w z : Nat) (H : fast r w z = true) : check r = true := by\n  by_cases hn : ((active r).foldl (fun h e => h+e.2) 0) % 3 = 1\n  · simp [fast, hn] at H\n    simp [check, hn]\n    obtain ⟨h1,h2⟩ := H\n    refine ⟨givesSearch _ _ _ _ h1, ?_⟩\n    by_cases he : r ∈ exceptions\n    · simpa [he] using h2\n    · have hx := givesSearch true _ _ _ (by simpa [he] using h2)\n      simp [he] at *\n      exact hx\n  · simpa [check,hn] using (show !exceptions.contains r = true by simpa [fast,hn] using H)\n"
END="theorem expanded (r : Nat) (hr : r < 19683) : check r = true := by\n  have hs : shard (r/81) = true := allShards (r/81) (by omega)\n  have hm : r % 81 ∈ List.range 81 := List.mem_range.mpr (by omega)\n  have hh := (List.all_eq_true.mp hs) (r%81) hm\n  have he : 81*(r/81)+r%81 = r := by omega\n  rwa [he] at hh\ntheorem exceptionTotals :\n    exceptions.all (fun r => ((active r).foldl (fun h e => h+e.2) 0) == 4) = true := by decide\ntheorem shiftedBand (h u t x y : Nat)\n    (lo : h+1 ≤ x+t) (hi : x ≤ h+t)\n    (dlo : x+u ≤ y+1) (dhi : y ≤ x+u+1) :\n    h+u+1 ≤ y+(t+1) ∧ y ≤ h+u+(t+1) := by omega\n#print axioms expanded\n#print axioms exceptionTotals\n#print axioms shiftedBand\n"

import sys
base = BASE

from functools import lru_cache
power=[3**i for i in range(9)]
C=[[(a,(p+k-(0,i//3,i%3)[a])%3) for a in range(3) for k in range(d)] for i in range(9) for d in range(3) for p in range(3)]
def witness(r,t):
 d=[r//z%3 for z in power]; n=sum(d)
 if n%3!=1:return 0
 h=(n-1)//3; a=[(i,x) for i,x in enumerate(d) if x]; H=[[0]*3 for _ in range(3)]
 def dfs(j,w):
  if j==len(a):
   return w if all(h+1-t[i]<=z<=h+t[i] for i in range(3) for z in H[i]) else None
  i,x=a[j]
  for p in range(3):
   cc=C[9*i+3*x+p]
   for v,k in cc:H[v][k]+=1
   y=dfs(j+1,w+p*power[i]) if all(max(H[v])<=h+t[v] for v in range(3)) else None
   for v,k in cc:H[v][k]-=1
   if y is not None:return y
  return None
 return dfs(0,0)
def emit(q):
 w=[witness(81*q+j,(1,1,2)) for j in range(81)]
 z=[witness(81*q+j,(1,1,1)) or 0 for j in range(81)]
 assert all(v is not None for v in w)
 print(f"private def w{q} : Array Nat := #{w}")
 print(f"private def z{q} : Array Nat := #{z}")
 print(f"private theorem sf{q} : (List.range 81).all (fun j => fast (81*{q}+j) (w{q}[j]?.getD 0) (z{q}[j]?.getD 0)) = true := by decide")
 print(f"private theorem s{q} : shard {q} = true := by")
 print("  unfold shard")
 print("  apply List.all_eq_true.mpr")
 print("  intro j hj")
 print(f"  exact fast_sound _ _ _ ((List.all_eq_true.mp sf{q}) j hj)")

sys.stdout.write(base)
for q in range(243): emit(q)
print("private theorem allShards (q : Nat) (hq : q < 243) : shard q = true := by")
def branch(lo,hi,depth):
 indent=' '*depth
 if hi-lo==1:
  print(f"{indent}have hqeq : q = {lo} := by omega")
  print(f"{indent}rw [hqeq]")
  print(f"{indent}exact s{lo}")
 else:
  m=(lo+hi)//2
  print(f"{indent}by_cases h{m} : q < {m}")
  print(indent+"·",end=" ")
  write_branch(lo,m,depth+2)
  print(indent+"·",end=" ")
  write_branch(m,hi,depth+2)
def write_branch(lo,hi,depth):
 if hi-lo==1:
  print(f"have hqeq : q = {lo} := by omega")
  print(" "*depth+"rw [hqeq]")
  print(" "*depth+f"exact s{lo}")
 else:
  m=(lo+hi)//2
  print(f"by_cases h{m} : q < {m}")
  print(" "*depth+"·",end=" ")
  write_branch(lo,m,depth+2)
  print(" "*depth+"·",end=" ")
  write_branch(m,hi,depth+2)
branch(0,243,2)
sys.stdout.write(END+"\ndef residueTotal (r : Nat) : Nat := (active r).foldl (fun h e => h+e.2) 0\ntheorem accepted (r : Nat) (hr : r < 19683) (ht : residueTotal r % 3 = 1) :\n  search false ((residueTotal r-1)/3) (active r) [] = true ∧\n    search true ((residueTotal r-1)/3) (active r) [] = !exceptions.contains r := by\n  have hh := expanded r hr\n  unfold check at hh\n  change (if residueTotal r % 3 == 1 then\n      search false ((residueTotal r-1)/3) (active r) [] &&\n        (search true ((residueTotal r-1)/3) (active r) [] == !exceptions.contains r)\n      else !exceptions.contains r) = true at hh\n  simpa [ht] using hh\ntheorem shiftedBandGeneral (h u t d x y : Nat)\n    (lo : h+1 ≤ x+t) (hi : x ≤ h+t)\n    (dlo : x+u ≤ y+d) (dhi : y ≤ x+u+d) :\n    h+u+1 ≤ y+(t+d) ∧ y ≤ h+u+(t+d) := by omega\n#print axioms accepted\n#print axioms shiftedBandGeneral\n\ntheorem prefixCertificate (r : Nat) (hr : r<19683) (ht : residueTotal r % 3 = 1) :\n    (∃ out, planned (active r) out ∧ good false ((residueTotal r-1)/3) out.reverse = true) ∧\n    ((∃ out, planned (active r) out ∧ good true ((residueTotal r-1)/3) out.reverse = true) ↔\n      exceptions.contains r = false) := by\n  obtain ⟨hp, hn⟩ := accepted r hr ht\n  constructor\n  · simpa using (search_spec false _ _ []).mp hp\n  · have he := search_spec true ((residueTotal r-1)/3) (active r) []\n    simp only [List.append_nil] at he\n    rw [← he, hn]\n    simp\n#print axioms prefixCertificate\nend TokushigeResidue\n")
