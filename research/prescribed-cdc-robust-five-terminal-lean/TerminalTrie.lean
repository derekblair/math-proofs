import TerminalMain

namespace TripodTerminal

def fluxOr (x y : Flux) : Flux :=
  ⟨x.a ||| y.a, x.b ||| y.b, x.c ||| y.c, x.d ||| y.d⟩

def varying (a b : Flux) : Nat :=
  let aa := a.a ^^^ b.a
  let bb := a.b ^^^ b.b
  let cc := a.c ^^^ b.c
  let dd := a.d ^^^ b.d
  if dd != 0 then 192 + dd.toNat.log2
  else if cc != 0 then 128 + cc.toNat.log2
  else if bb != 0 then 64 + bb.toNat.log2
  else aa.toNat.log2

def commonRows (rs : Array Row) : Flux :=
  rs.toList.foldl (fun f r => commonAnd f r.f) ⟨~~~0,~~~0,~~~0,~~~0⟩

theorem commonRows_sub {rs : Array Row} {r : Row} (h : r ∈ rs) :
    Sub (commonRows rs) r.f := by
  have hh : r.f ∈ rs.toList.map Row.f := List.mem_map.mpr ⟨r, by simpa using h, rfl⟩
  have hc := common_fold ⟨~~~0,~~~0,~~~0,~~~0⟩ (rs.toList.map Row.f) (Or.inl hh)
  simpa only [List.foldl_map] using hc

inductive Tree where
  | leaf (common : Flux) (rows : Array Row)
  | fork (common : Flux) (left right : Tree)

def mkTrie (fuel : Nat) (rs : Array Row) : Tree :=
  let c := commonRows rs
  match fuel with
  | 0 => .leaf c rs
  | k+1 => if rs.size ≤ 16 then .leaf c rs else
    let sup := rs.foldl (fun f r => fluxOr f r.f) ⟨0,0,0,0⟩
    let q := varying c sup
    let rs0 := rs.filter (fun r => !r.f.contains q)
    let rs1 := rs.filter (fun r => r.f.contains q)
    if rs0.isEmpty || rs1.isEmpty then .leaf c rs
    else .fork c (mkTrie k rs0) (mkTrie k rs1)

def accept (x y : Row) : Bool :=
  !disj x.f y.f || !robust x.s y.s || good x.f y.f

def Tree.query (tr : Tree) (x : Row) : Bool :=
  match tr with
  | .leaf c rs => !disj x.f c || rs.all (accept x)
  | .fork c l r => !disj x.f c || (l.query x && r.query x)

theorem trie_query_sound (fuel : Nat) {rs : Array Row} {x y : Row}
    (hy : y ∈ rs) (hd : disj x.f y.f = true) (hr : robust x.s y.s = true)
    (pass : (mkTrie fuel rs).query x = true) : good x.f y.f = true := by
  induction fuel generalizing rs
  all_goals
    have hc : disj x.f (commonRows rs) = true :=
      disj_sub (by simp [Sub]) (commonRows_sub hy) hd
    have leaf (h : rs.all (accept x) = true) : good x.f y.f = true := by
      have h' := Array.all_eq_true_iff_forall_mem.mp h y hy
      simpa [accept, hd, hr] using h'
  case zero => exact leaf (by simpa [mkTrie, Tree.query, hc] using pass)
  case succ k ih =>
    simp only [mkTrie] at pass
    split at pass
    · exact leaf (by simpa [Tree.query,hc] using pass)
    · split at pass
      · exact leaf (by simpa [Tree.query,hc] using pass)
      · simp only [Tree.query, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at pass
        rename_i hlarge hnonempty
        let q := varying (commonRows rs) (rs.foldl (fun f r => fluxOr f r.f) ⟨0,0,0,0⟩)
        by_cases hq : y.f.contains q = true
        · have hm : y ∈ rs.filter (fun r => r.f.contains q) := by
            rw [Array.mem_filter]
            exact ⟨hy,hq⟩
          exact ih hm pass.2
        · have hm : y ∈ rs.filter (fun r => !r.f.contains q) := by
            rw [Array.mem_filter]
            exact ⟨hy, by simp [hq]⟩
          exact ih hm pass.1

end TripodTerminal

namespace TripodTerminal
def relabelRows (rows : Array Row) (i : Nat) : Array Row :=
  let move := mkMove perms[i]!
  rows.map (fun r => ⟨move.flux r.f, permSig move.pm r.s⟩)

def trial (rows : Array Row) (i : Nat) : Bool :=
  let tr := mkTrie 256 (relabelRows rows i)
  rows.all tr.query

theorem trial_sound {rows : Array Row} {x y : Row} {k : Nat}
    (pass : trial rows k = true) (hx : x ∈ rows) (hy : y ∈ rows)
    (hh : let move := mkMove perms[k]!
          robust x.s (permSig move.pm y.s) = true)
    (hd : disj x.f ((mkMove perms[k]!).flux y.f) = true) :
    good x.f ((mkMove perms[k]!).flux y.f) = true := by
  have hc := Array.all_eq_true_iff_forall_mem.mp pass x hx
  apply trie_query_sound 256 (rs := relabelRows rows k)
    (y := ⟨(mkMove perms[k]!).flux y.f, permSig (mkMove perms[k]!).pm y.s⟩) _ hd hh hc
  exact Array.mem_map_of_mem hy

def trieShard (lines : Array String) (start stop : Nat) : Bool :=
  match readRows lines with
  | none => false
  | some rows => (Array.range (min 120 stop - start)).all fun i => trial rows (start+i)

theorem trie_shard_sound {lines : Array String} {rows : Array Row} {start stop k : Nat}
    (read : readRows lines = some rows) (pass : trieShard lines start stop = true)
    (kl : start ≤ k) (kr : k < min 120 stop)
    {x y : Row} (hx : x ∈ rows) (hy : y ∈ rows)
    (hh : let move := mkMove perms[k]!
          robust x.s (permSig move.pm y.s) = true)
    (hd : disj x.f ((mkMove perms[k]!).flux y.f) = true) :
    good x.f ((mkMove perms[k]!).flux y.f) = true := by
  simp only [trieShard, read] at pass
  have hk : k - start ∈ Array.range (min 120 stop-start) := by rw [Array.mem_range]; omega
  have hc := Array.all_eq_true_iff_forall_mem.mp pass (k-start) hk
  rw [show start + (k-start) = k by omega] at hc
  exact trial_sound hc hx hy hh hd

#print axioms trie_shard_sound

def trieRun (args : List String) : IO Unit := do
  let some path := args[0]? | throw (IO.userError "profile file required")
  let start := args[1]?.bind String.toNat? |>.getD 0
  let stop := args[2]?.bind String.toNat? |>.getD 120
  let ls ← IO.FS.lines (System.FilePath.mk path)
  let some rows := readRows ls | throw (IO.userError "malformed profile or unexpected row count")
  let out ← IO.getStdout
  out.putStrLn s!"TRIE rows {rows.size}"
  out.flush
  for k in [start:min 120 stop] do
    if !trial rows k then throw (IO.userError s!"FAIL perm {k}")
    out.putStrLn s!"PASS perm {k}"
    out.flush
end TripodTerminal
