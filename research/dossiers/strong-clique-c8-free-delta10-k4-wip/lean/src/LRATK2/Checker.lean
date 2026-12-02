import LRATK2.Basic

set_option Elab.async false

namespace LRATK2

/-- Default fuel for `Trie4` (`4^10 = 1,048,576` keys; stops early when `k == 0`). -/
def defaultFuel : Nat := 10

/-- Fuel-driven Radix-4 lookup via `Nat.rec` (no `brecOn`). -/
def Trie4.get (fuel : Nat) : Trie4 α → Nat → Option α :=
  Nat.rec (motive := fun _ => Trie4 α → Nat → Option α)
    (fun t k =>
      Bool.casesOn (Nat.beq k 0) none
        (Trie4.casesOn t none fun v _ _ _ _ => v))
    (fun _ ih t k =>
      Trie4.casesOn t none fun v c0 c1 c2 c3 =>
        Bool.casesOn (Nat.beq k 0)
          (let q := Nat.div k 4
           let r := Nat.mod k 4
           Bool.casesOn (Nat.ble r 1)
             (Bool.casesOn (Nat.beq r 2) (ih c3 q) (ih c2 q))
             (Bool.casesOn (Nat.beq r 0) (ih c1 q) (ih c0 q)))
          v)
    fuel

/-- Fuel-driven Radix-4 set/delete (`x = some c` inserts, `x = none` deletes).
    When `fuel = 0` and `k ≠ 0`, returns `t` unchanged (never overwrites the wrong key). -/
def Trie4.set (fuel : Nat) : Trie4 α → Nat → Option α → Trie4 α :=
  Nat.rec (motive := fun _ => Trie4 α → Nat → Option α → Trie4 α)
    (fun t k x =>
      Bool.casesOn (Nat.beq k 0) t
        (Trie4.casesOn t (.node x .empty .empty .empty .empty)
          fun _ c0 c1 c2 c3 => .node x c0 c1 c2 c3))
    (fun _ ih t k x =>
      let e := Trie4.empty
      Trie4.casesOn t
        (Bool.casesOn (Nat.beq k 0)
          (let q := Nat.div k 4; let r := Nat.mod k 4
           Bool.casesOn (Nat.ble r 1)
             (Bool.casesOn (Nat.beq r 2) (.node none e e e (ih e q x)) (.node none e e (ih e q x) e))
             (Bool.casesOn (Nat.beq r 0) (.node none e (ih e q x) e e) (.node none (ih e q x) e e e)))
          (.node x e e e e))
        fun v c0 c1 c2 c3 =>
          Bool.casesOn (Nat.beq k 0)
            (let q := Nat.div k 4; let r := Nat.mod k 4
             Bool.casesOn (Nat.ble r 1)
               (Bool.casesOn (Nat.beq r 2) (.node v c0 c1 c2 (ih c3 q x)) (.node v c0 c1 (ih c2 q x) c3))
               (Bool.casesOn (Nat.beq r 0) (.node v c0 (ih c1 q x) c2 c3) (.node v (ih c0 q x) c1 c2 c3)))
            (.node x c0 c1 c2 c3))
    fuel

/-- 3-line order-preserving modulo-4 list splitter (1 constructor/step).
    For `xs = [a1, a2, a3, a4, a5, ...]`, returns `(s1, s2, s3, s0)` where:
    `s1 = [a1, a5, ...]`, `s2 = [a2, a6, ...]`, `s3 = [a3, a7, ...]`, `s0 = [a4, a8, ...]`. -/
def split4Aux : List (Option α) →
    List (Option α) × List (Option α) × List (Option α) × List (Option α)
  | [] => ([], [], [], [])
  | x :: xs =>
    let (a, b, c, d) := split4Aux xs
    (x :: d, a, b, c)

/-- Bottom-up `Trie4` builder from an index-0 list `xs` via `Nat.rec` on `fuel`.
    Key `i` receives `xs[i]` (for `i < 4^fuel`). Allocates `O(N)` nodes, zero path copying. -/
def Trie4.ofOptList (fuel : Nat) : List (Option α) → Trie4 α :=
  Nat.rec (motive := fun _ => List (Option α) → Trie4 α)
    (fun xs => match xs with
      | [] => .empty
      | h :: _ => .node h .empty .empty .empty .empty)
    (fun _ ih xs => match xs with
      | [] => .empty
      | h :: rest =>
        match rest with
        | [] => .node h .empty .empty .empty .empty
        | _ =>
          let (s1, s2, s3, s0) := split4Aux rest
          let s0' := match s0 with | [] => [] | _ => none :: s0
          .node h (ih s0') (ih s1) (ih s2) (ih s3))
    fuel

/-- Load initial CNF `F` at 1-based DIMACS clause IDs `1 .. F.length` (ID 0 is `none`). -/
def ClauseDB.ofCNF (fuel : Nat) (F : CNF) : ClauseDB :=
  Trie4.ofOptList fuel (none :: F.map some)

/-- Delete a list of clause IDs from `db`. -/
def ClauseDB.delList (fuel : Nat) : ClauseDB → List Nat → ClauseDB
  | db, [] => db
  | db, id :: ids => ClauseDB.delList fuel (Trie4.set fuel db id none) ids

/-- Bulk-insert `(id, clause)` pairs into `db` (used to seed chunk `j` with prior proved clauses). -/
def ClauseDB.insertList (fuel : Nat) : ClauseDB → List (Nat × Clause) → ClauseDB
  | db, [] => db
  | db, (id, c) :: rest => ClauseDB.insertList fuel (Trie4.set fuel db id (some c)) rest

/-- Negate all literals of clause `c` into partial assignment `a`.
    Returns `none` if a contradiction occurs immediately (`c` is a tautology). -/
def assignNeg : BitAssign → Clause → Option BitAssign
  | a, [] => some a
  | a, l :: ls =>
    Bool.casesOn (BitAssign.has a l)
      (assignNeg (BitAssign.add a (Lit.neg l)) ls)
      none

/-- Outcome of reducing a clause under a partial assignment. -/
inductive ReduceRes where
  | conflict
  | unit (l : Lit)
  | nonUnit

/-- Reduce clause `c` under partial assignment `a` (1 bitset query per literal).
    Handles duplicate literals (`u0 == l`) and already-true unit literals cleanly. -/
def reduceAux (a : BitAssign) : Option Lit → Clause → ReduceRes
  | none,   [] => .conflict
  | some u, [] => .unit u
  | u, l :: ls =>
    Bool.casesOn (BitAssign.has a (Lit.neg l))
      (Option.casesOn u
        (reduceAux a (some l) ls)
        fun u0 => Bool.casesOn (Nat.beq u0 l) .nonUnit (reduceAux a u ls))
      (reduceAux a u ls)

/-- Walk LRAT hint IDs in order, propagating units until a conflict is reached. -/
def checkHints (fuel : Nat) (db : ClauseDB) : BitAssign → List Nat → Bool
  | _, [] => false
  | a, h :: hs =>
    Option.casesOn (Trie4.get fuel db h) false fun cl =>
      match reduceAux a none cl with
      | .conflict => true
      | .unit u   => checkHints fuel db (BitAssign.add a u) hs
      | .nonUnit  => false

/-- Verify that clause `c` is RUP-implied by `db` using `hints`. -/
def checkRup (fuel : Nat) (db : ClauseDB) (c : Clause) (hints : List Nat) : Bool :=
  Option.casesOn (assignNeg BitAssign.empty c) true fun a =>
    checkHints fuel db a hints

/-- Outcome of executing a sequence of LRAT proof steps. -/
inductive StepRes where
  | unsat
  | ok (db : ClauseDB)
  | err

/-- Execute a list of LRAT actions on `db`. -/
def runSteps (fuel : Nat) : ClauseDB → Proof → StepRes
  | db, [] => .ok db
  | db, .addRup id c hints :: rest =>
    Bool.casesOn (checkRup fuel db c hints) .err
      (runSteps fuel (Trie4.set fuel db id (some c)) rest)
  | db, .del ids :: rest =>
    runSteps fuel (ClauseDB.delList fuel db ids) rest
  | db, .addEmpty _ hints :: _ =>
    Bool.casesOn (checkRup fuel db [] hints) .err .unsat

/-- Main single-shot LRAT checker (parameterized by fuel). -/
def checkWithFuel (fuel : Nat) (F : CNF) (P : Proof) : Bool :=
  match runSteps fuel (ClauseDB.ofCNF fuel F) P with
  | .unsat => true
  | _      => false

/-- Public top-level checker (`check : CNF → Proof → Bool`). -/
def check (F : CNF) (P : Proof) : Bool :=
  checkWithFuel defaultFuel F P

/-- Extract `(id, clause)` pairs added by `addRup` actions in a proof chunk. -/
def addedClauses : Proof → List (Nat × Clause)
  | [] => []
  | .addRup id c _ :: rest => (id, c) :: addedClauses rest
  | .del _ :: rest         => addedClauses rest
  | .addEmpty _ _ :: _     => []

/-- Chunk checker (intermediate chunk): succeeds iff `runSteps` returns `.ok _` or `.unsat`. -/
def checkChunk (fuel : Nat) (db : ClauseDB) (P : Proof) : Bool :=
  match runSteps fuel db P with
  | .ok _  => true
  | .unsat => true
  | .err   => false

/-- Final chunk checker: succeeds iff `runSteps` derives the empty clause (`.unsat`). -/
def checkFinal (fuel : Nat) (db : ClauseDB) (P : Proof) : Bool :=
  match runSteps fuel db P with
  | .unsat => true
  | _      => false

/-! ### Packed `Nat`-word Decoders (for large CNFs / LRAT proofs) -/

/-- Unpack 16 LSB-first base-`base` tokens from one packed `Nat` word onto `acc` (unrolled, zero `Nat.rec`). -/
def unpackWord16 (base : Nat) (w : Nat) (acc : List Nat) : List Nat :=
  let t0  := Nat.mod w base;   let w1  := Nat.div w base
  let t1  := Nat.mod w1 base;  let w2  := Nat.div w1 base
  let t2  := Nat.mod w2 base;  let w3  := Nat.div w2 base
  let t3  := Nat.mod w3 base;  let w4  := Nat.div w3 base
  let t4  := Nat.mod w4 base;  let w5  := Nat.div w4 base
  let t5  := Nat.mod w5 base;  let w6  := Nat.div w5 base
  let t6  := Nat.mod w6 base;  let w7  := Nat.div w6 base
  let t7  := Nat.mod w7 base;  let w8  := Nat.div w7 base
  let t8  := Nat.mod w8 base;  let w9  := Nat.div w8 base
  let t9  := Nat.mod w9 base;  let w10 := Nat.div w9 base
  let t10 := Nat.mod w10 base; let w11 := Nat.div w10 base
  let t11 := Nat.mod w11 base; let w12 := Nat.div w11 base
  let t12 := Nat.mod w12 base; let w13 := Nat.div w12 base
  let t13 := Nat.mod w13 base; let w14 := Nat.div w13 base
  let t14 := Nat.mod w14 base; let w15 := Nat.div w14 base
  let t15 := Nat.mod w15 base
  t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 ::
  t8 :: t9 :: t10 :: t11 :: t12 :: t13 :: t14 :: t15 :: acc

/-- Unpack a list of packed `Nat` words into a flat token list. -/
def unpackWords (base : Nat) : List Nat → List Nat
  | [] => []
  | w :: ws => unpackWord16 base w (unpackWords base ws)

/-- Decode CNF token stream: literals ≥ 2, `0` = end of clause, `1` = end of stream.
    Distinct `1` sentinel guarantees trailing padding cannot forge an empty clause. -/
def parseCNFToks : List Nat → Clause → CNF → CNF
  | [], _, acc => acc.reverse
  | t :: ts, cur, acc =>
    Bool.casesOn (Nat.beq t 1)
      (Bool.casesOn (Nat.beq t 0)
        (parseCNFToks ts (t :: cur) acc)
        (parseCNFToks ts [] (cur.reverse :: acc)))
      acc.reverse

/-- Decode a packed CNF from `words` in base `base`. -/
def decodeCNF (base : Nat) (words : List Nat) : CNF :=
  parseCNFToks (unpackWords base words) [] []

/-- Collect tokens up to the first `0` sentinel, returning `(collected, remaining)`. -/
def takeUntilZero : List Nat → List Nat → List Nat × List Nat
  | [], acc => (acc.reverse, [])
  | t :: ts, acc =>
    Bool.casesOn (Nat.beq t 0)
      (takeUntilZero ts (t :: acc))
      (acc.reverse, ts)

/-- Decode Proof token stream (`Nat.rec` on `fuel` for structural recursion):
    `0` = end of stream;
    `1, id, lits..., 0, hints..., 0` = `addRup`;
    `2, ids..., 0` = `del`;
    `3, id, hints..., 0` = `addEmpty`. -/
def parseProofToks (fuel : Nat) : List Nat → Proof → Proof :=
  Nat.rec (motive := fun _ => List Nat → Proof → Proof)
    (fun _ acc => acc.reverse)
    (fun _ ih ts acc =>
      match ts with
      | [] => acc.reverse
      | tag :: rest =>
        Bool.casesOn (Nat.beq tag 0)
          (Bool.casesOn (Nat.beq tag 1)
            (Bool.casesOn (Nat.beq tag 2)
              -- tag = 3 (addEmpty)
              (match rest with
               | [] => acc.reverse
               | id :: r1 =>
                 let (hints, r2) := takeUntilZero r1 []
                 ih r2 (.addEmpty id hints :: acc))
              -- tag = 2 (del)
              (let (ids, r1) := takeUntilZero rest []
               ih r1 (.del ids :: acc)))
            -- tag = 1 (addRup)
            (match rest with
             | [] => acc.reverse
             | id :: r1 =>
               let (lits, r2) := takeUntilZero r1 []
               let (hints, r3) := takeUntilZero r2 []
               ih r3 (.addRup id lits hints :: acc)))
          acc.reverse)
    fuel

/-- Decode a packed LRAT proof from `words` in base `base` with `nActions` fuel. -/
def decodeProof (base nActions : Nat) (words : List Nat) : Proof :=
  parseProofToks nActions (unpackWords base words) []

/-! ### Modular Shard / Snapshot Helpers (for large multi-shard proofs) -/

/-- Structural equality on clauses (`List Nat`) via `Nat.beq`. -/
def clauseBeq : Clause → Clause → Bool
  | [], [] => true
  | x :: xs, y :: ys => Bool.casesOn (Nat.beq x y) false (clauseBeq xs ys)
  | _, _ => false

/-- Structural equality on `Option Clause`. -/
def optClauseBeq : Option Clause → Option Clause → Bool
  | none, none => true
  | some a, some b => clauseBeq a b
  | _, _ => false

/-- Fuel-bounded structural equality on `ClauseDB` (returns `false` on fuel exhaustion of a `.node`). -/
def ClauseDB.beq (fuel : Nat) : ClauseDB → ClauseDB → Bool :=
  Nat.rec (motive := fun _ => ClauseDB → ClauseDB → Bool)
    (fun t1 t2 =>
      Trie4.casesOn t1
        (Trie4.casesOn t2 true (fun _ _ _ _ _ => false))
        (fun _ _ _ _ _ => false))
    (fun _ ih t1 t2 =>
      Trie4.casesOn t1
        (Trie4.casesOn t2 true (fun _ _ _ _ _ => false))
        (fun v1 a0 a1 a2 a3 =>
          Trie4.casesOn t2 false
            (fun v2 b0 b1 b2 b3 =>
              optClauseBeq v1 v2 && ih a0 b0 && ih a1 b1 && ih a2 b2 && ih a3 b3)))
    fuel

/-- Linear subsequence check (`isSubseq sup sub = true` iff `sub` occurs in order inside `sup`).
    Structurally recursive on `sup` (zero `WellFounded.fix`, kernel-reducible). -/
def isSubseq : CNF → CNF → Bool
  | _, [] => true
  | [], _ :: _ => false
  | y :: ys, x :: xs =>
    Bool.casesOn (clauseBeq x y) (isSubseq ys (x :: xs)) (isSubseq ys xs)

/-- Insert only entries matching `(id ≠ 0 ∧ id % m = r)` at key `id / m` into a shard sub-trie. -/
def ClauseDB.insertShard (m r fuel : Nat) : ClauseDB → List (Nat × Clause) → ClauseDB
  | sub, [] => sub
  | sub, (id, c) :: rest =>
    Bool.casesOn (Bool.and (!(Nat.beq id 0)) (Nat.beq (Nat.mod id m) r))
      (ClauseDB.insertShard m r fuel sub rest)
      (ClauseDB.insertShard m r fuel (Trie4.set fuel sub (Nat.div id m) (some c)) rest)

/-! ### M5 Optimizations (O1 Core DB, O2 Separated `adds_j`, O3 `ClauseDB.isSubset` Live Snapshots) -/

/-- Structural equality on `(Nat × Clause)` add summaries. -/
def addsEq : List (Nat × Clause) → List (Nat × Clause) → Bool
  | [], [] => true
  | (id1, c1) :: r1, (id2, c2) :: r2 =>
    Bool.casesOn (Nat.beq id1 id2) false
      (Bool.casesOn (clauseBeq c1 c2) false (addsEq r1 r2))
  | _, _ => false

/-- Check chunk `P` against `db` AND confirm `addedClauses P` equals compact summary `A` (`O2`). -/
def checkChunkAdds (fuel : Nat) (db : ClauseDB) (P : Proof) (A : List (Nat × Clause)) : Bool :=
  checkChunk fuel db P && addsEq (addedClauses P) A

/-- Two-state structural parser for packed `(id, clause)` stream (`0` ends clause, `0` as `id` ends stream). -/
def parseAddsAux : List Nat → Bool → Nat → Clause → List (Nat × Clause) → List (Nat × Clause)
  | [], _, _, _, acc => acc.reverse
  | t :: ts, false, _, _, acc =>
    Bool.casesOn (Nat.beq t 0)
      (parseAddsAux ts true t [] acc)
      acc.reverse
  | t :: ts, true, cid, lits, acc =>
    Bool.casesOn (Nat.beq t 0)
      (parseAddsAux ts true cid (t :: lits) acc)
      (parseAddsAux ts false 0 [] ((cid, lits.reverse) :: acc))

/-- Decode a packed `(Nat × Clause)` add-list from `words` in base `base`. -/
def decodeAdds (base : Nat) (words : List Nat) : List (Nat × Clause) :=
  parseAddsAux (unpackWords base words) false 0 [] []

/-- Option-clause subset predicate (`none` is permitted even if `sup` holds `some _`). -/
def optClauseSubset : Option Clause → Option Clause → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => clauseBeq a b

/-- Fuel-bounded subset check (`O3`): `isSubset fuel sub sup = true` implies every `some c`
    in `sub` at depth `≤ fuel` equals the entry at the same key in `sup`. -/
def ClauseDB.isSubset (fuel : Nat) : ClauseDB → ClauseDB → Bool :=
  Nat.rec (motive := fun _ => ClauseDB → ClauseDB → Bool)
    (fun sub sup =>
      Trie4.casesOn sub true fun v1 _ _ _ _ =>
        Trie4.casesOn sup (optClauseSubset v1 none) fun v2 _ _ _ _ =>
          optClauseSubset v1 v2)
    (fun _ ih sub sup =>
      Trie4.casesOn sub true fun v1 a0 a1 a2 a3 =>
        Trie4.casesOn sup false fun v2 b0 b1 b2 b3 =>
          optClauseSubset v1 v2 && ih a0 b0 && ih a1 b1 && ih a2 b2 && ih a3 b3)
    fuel

/-- Single-pass CNF metadata + core-subsequence check (`O1`): evaluates `F` once in kernel WHNF. -/
def checkCNFShard (F core : CNF) (n : Nat) (chkHd : Bool) (hd : Clause) (chkTl : Bool) (tl : Clause) : Bool :=
  Nat.beq F.length n &&
  Bool.casesOn chkHd true (optClauseBeq F.head? (some hd)) &&
  Bool.casesOn chkTl true (optClauseBeq F.getLast? (some tl)) &&
  isSubseq F core

end LRATK2
