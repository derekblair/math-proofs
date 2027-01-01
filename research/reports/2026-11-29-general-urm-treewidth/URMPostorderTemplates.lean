import URMPostorderBound

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w : ℕ}

/-- Leaf, insert, forget, edge with two mask bits, join with
one order bit. No graph, numerical weights or tree in the index. -/
abbrev Kind (b : ℕ) :=
  Fin 1 ⊕ Fin b ⊕ Fin b ⊕ (Fin b × Fin b × Bool × Bool) ⊕ Bool

def kinds (b : ℕ) := 3 + 2*b + 4*b*b

theorem kinds_eq (b : ℕ) : Fintype.card (Kind b) = kinds b := by
  simp only [Kind,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    kinds]
  ring

abbrev Library (b d w : ℕ) := Kind b → Image b d w

noncomputable def template : Kind b → Inst b
  | .inl _ => .start [(key (initial b),0,1)]
  | .inr (.inl x) => .one (introduce x)
  | .inr (.inr (.inl x)) => .one (forget x)
  | .inr (.inr (.inr (.inl (x,y,r,a)))) => .one (edge Polynomial.X x y r a 1)
  | .inr (.inr (.inr (.inr side))) => .two side join

noncomputable def library (e : Book b) (d w : ℕ) : Library b d w :=
  fun k => image (bank e d w (template k))

def replaceScore (v : BitVec (w+1)) (x : Item b d w) : Item b d w :=
  (x.1,(mask (x.2.1.getLsbD 0) v).bits,x.2.2)

def adjust (v : BitVec (w+1)) (z : Image b d w) : Image b d w :=
  (z.1,fun i j l => (z.2 i j l).map (replaceScore v))

/-- The low bit of the template score distinguishes chosen and
skipped branches. The actual score can be zero or negative. -/
theorem edge_replace (e : Book b) (d w : ℕ) (x y : Fin b) (r a : Bool)
    (u : State b) (v : ℤ) :
    (batch e d w (edge Polynomial.X x y r a 1 u)).map
      (replaceScore (v : BitVec (w+1))) = batch e d w (edge Polynomial.X x y r a v u) := by
  have skip (p : Output.Entry b) :
      replaceScore (v : BitVec (w+1)) (encode e d w (finish 0 (1 : Poly) p)) =
        encode e d w (finish 0 (1 : Poly) p) := by
    simp [replaceScore,encode,load,finish,mask]
  have take (p : Output.Entry b) :
      replaceScore (v : BitVec (w+1)) (encode e d w (finish 1 (-Polynomial.X : Poly) p)) =
        encode e d w (finish v (-Polynomial.X : Poly) p) := by
    simp [replaceScore,encode,load,finish,mask]
  cases r <;> cases a <;>
    simp only [batch,edge,Bool.false_eq_true,ite_false,ite_true,List.map_append,
      List.map_nil,List.map_map,Function.comp_def,skip,take]

theorem edge_image (e : Book b) (d w : ℕ) (x y : Fin b) (r a : Bool) (v : ℤ) :
    adjust (v : BitVec (w+1)) (image (bank e d w (.one (edge Polynomial.X x y r a 1)))) =
      image (bank e d w (.one (edge Polynomial.X x y r a v))) := by
  refine Prod.ext rfl ?_
  funext i j l
  simp only [adjust,image,bank,padded,← List.getElem?_map,edge_replace]

/-- One input bit per kind, a patch-enable bit and one score word. -/
abbrev Command (b w : ℕ) := (Kind b → Bool) × Bool × BitVec (w+1)

local instance : FinEnum Bool := FinEnum.ofList [false,true] (by intro b; cases b <;> simp)
local instance : DecidableEq (Kind b) := FinEnum.decEq

def cmd (w : ℕ) (k : Kind b) (v : Option ℤ := none) : Command b w :=
  (fun i : Kind b => decide (i = k), v.isSome, ((v.getD 0 : ℤ) : BitVec (w+1)))

def chooseBank (L : Library b d w) (pins : Kind b → Bool) :
    List (Kind b) → Block (Image b d w)
  | [] => ⟨L (.inl 0),0⟩
  | i::is =>
    let r := chooseBank L pins is
    ⟨if pins i then L i else r.bits, r.gates+4*bankBits b d w⟩

theorem choose_bits (L : Library b d w) (k : Kind b) (ks : List (Kind b)) (h : k ∈ ks) :
    (chooseBank L (fun i : Kind b => decide (i = k)) ks).bits = L k := by
  induction ks with
  | nil => simp at h
  | cons i is ih =>
    by_cases eq : i = k
    · simp [chooseBank,eq]
    · simp only [chooseBank,decide_eq_true_eq,ite_eq_right eq]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

theorem choose_gates (L : Library b d w) (pins : Kind b → Bool) (ks : List (Kind b)) :
    (chooseBank L pins ks).gates = ks.length * (4*bankBits b d w) := by
  induction ks with
  | nil => simp [chooseBank]
  | cons i is ih => simp only [chooseBank,ih,List.length_cons,Nat.succ_mul]

/-- Reserve one AND per bit for adjustment, then a multiplexer
for the unmodified bank. Address decoding uses a one-hot vector. -/
def dispatch (L : Library b d w) (x : Command b w) : Block (Image b d w) :=
  let z := chooseBank L x.1 (FinEnum.toList (Kind b))
  ⟨if x.2.1 then adjust x.2.2 z.bits else z.bits,z.gates + 5*bankBits b d w⟩

def dispatchFee (b d w : ℕ) := kinds b * (4*bankBits b d w) + 5*bankBits b d w

theorem dispatch_gates (L : Library b d w) (x : Command b w) :
    (dispatch L x).gates = dispatchFee b d w := by
  have len : (FinEnum.toList (Kind b)).length = kinds b := by
    rw [← List.toFinset_card_of_nodup (FinEnum.nodup_toList (α := Kind b)),
      show (FinEnum.toList (Kind b)).toFinset = Finset.univ from by ext; simp,
      Finset.card_univ,kinds_eq]
  simp only [dispatch,choose_gates,len,dispatchFee]

theorem plain (L : Library b d w) (k : Kind b) :
    (dispatch L (cmd w k)).bits = L k := by
  simp only [dispatch,cmd,Option.isSome_none,Bool.false_eq_true,ite_false]
  exact choose_bits L k _ (by simp)

theorem weighted (e : Book b) (d w : ℕ) (x y : Fin b) (r a : Bool) (v : ℤ) :
    (dispatch (library e d w)
      (cmd w (.inr (.inr (.inr (.inl (x,y,r,a))))) (some v))).bits =
      image (bank e d w (.one (edge Polynomial.X x y r a v))) := by
  simp only [dispatch,cmd,Option.isSome_some,ite_true,Option.getD_some]
  rw [choose_bits _ _ _ (by simp)]
  exact edge_image e d w x y r a v

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.kinds_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.edge_replace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.edge_image
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.choose_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.choose_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.dispatch_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.plain
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.weighted
