import URMPostorderGraphPacketReply

/-!
Compile the local commands by indexing a bounded list of alternatives.
Decoders need only be left inverses. Failed operand reads give no offers,
and failed payload decodes in competition return the left payload. This
gives a list implementation for finite row formats, with no assumptions
about agreement of a separately supplied worker with the recurrence.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Ordinal
open Trial Script Typed
variable {K V : Type} {t j h R p w : Nat} {c : Codec K V j}

structure Format (c : Codec K V j) (R : Nat) where
  key : BitVec j → Option K
  payload : Word → Option V
  key_read : ∀ k, key (c.key k) = some k
  payload_read : ∀ v, payload (c.bits v) = some v
  size : ∀ v, (c.bits v).length = R

structure Fits (a : Algebra K V t) (h : Nat) : Prop where
  leaf : a.start.length ≤ 2^h
  unary : ∀ u k, (a.unary u k).length ≤ 2^h
  join : ∀ x y, (a.join x y).length ≤ 2^h

variable (f : Format c R) (a : Algebra K V t)

def decode (x : Word) : Option (K × V) :=
  let z := Keyed.read j x
  (f.key z.1).bind fun k => (f.payload z.2).map (k,·)

theorem decode_row (x : K × V) : decode f (row c x) = some x := by
  simp [decode,row,Keyed.roundtrip,encode,f.key_read,f.payload_read]

def best (x y : Word) : Word :=
  match f.payload x, f.payload y with
  | some u, some v => c.bits (a.best u v)
  | _, _ => x

def entries : Cmd t → Word → Word → Rows K V
  | .leaf,_,_ => a.start
  | .one u,x,_ => ((decode f x).map (single a u)).getD []
  | .join,x,y =>
    match decode f x, decode f y with
    | some l, some r => pair a l r
    | _, _ => []

def branch : Keyed.Branch t j := fun d x y i =>
  (entries f a d x y)[i]?.map (encode c)

theorem limited : Ledger.Limited (best f a) (branch f a) R where
  compete x y hx _ := by
    unfold best
    split
    · exact f.size _
    · exact hx
  offer d x y i z eq := by
    unfold branch at eq
    cases q : (entries f a d x y)[i]? with
    | none => rw [q] at eq; contradiction
    | some v =>
      rw [q,Option.map_some] at eq
      cases Option.some.inj eq
      exact f.size _

theorem select {A B : Type} (g : A → B) (xs : List A) (n : Nat) (le : xs.length ≤ n) :
    (List.range n).filterMap (fun i => xs[i]?.map g) = xs.map g := by
  induction n generalizing xs with
  | zero => simp at le; simp [le]
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
      simp only [List.getElem?_cons_zero,Option.map_some,List.getElem?_cons_succ,
        Function.comp_def,List.map_cons]
      rw [ih _ (Nat.le_of_succ_le_succ le)]

theorem laws (fit : Fits a h) : Laws a c (best f a) (branch f a) h where
  compete x y := by simp [best,f.payload_read]
  leaf := select (encode c) a.start _ fit.leaf
  one u x := by
    have eq : entries f a (.one u) (row c x) [] = single a u x := by
      simp [entries,decode_row]
    change (List.range (2^h)).filterMap (fun i => (entries f a (.one u) (row c x) [])[i]?.map (encode c)) = _
    rw [eq]
    exact select _ _ _ (by simpa only [single,scale,List.length_map] using fit.unary u x.1)
  join x y := by
    have eq : entries f a .join (row c x) (row c y) = pair a x y := by
      simp [entries,decode_row]
    change (List.range (2^h)).filterMap (fun i => (entries f a .join (row c x) (row c y))[i]?.map (encode c)) = _
    rw [eq]
    exact select _ _ _ (by simpa only [pair,scale,List.length_map] using fit.join x.1 y.1)

open Width

theorem run [DecidableEq K] (es : List (Row p w)) (suffix : Word) (initial : K)
    {codec : Codec K V (key (width es+1))}
    (fmt : Format codec (PacketReply.field es)) (alg : Algebra K V (width es))
    (fit : Fits alg (proposal (width es+1)))
    (zero : codec.key initial = Ruler.query (width es+1)) :
    PacketReply.Returns es suffix (best fmt alg) (branch fmt alg)
      (Readout.reply (PacketReply.field es)
        ((probe initial (solve alg (tree es))).map codec.bits)) :=
  PacketReply.typed es suffix initial (limited fmt alg) (laws fmt alg fit) zero

end URMBitRun.Graph.Ordinal

#print axioms URMBitRun.Graph.Ordinal.decode_row
#print axioms URMBitRun.Graph.Ordinal.limited
#print axioms URMBitRun.Graph.Ordinal.select
#print axioms URMBitRun.Graph.Ordinal.laws
#print axioms URMBitRun.Graph.Ordinal.run
