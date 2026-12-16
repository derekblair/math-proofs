import MathProofs.ATSPCore.Floods
import MathProofs.ATSPCore.GuardTests

/-! An explicit instruction list for both guard bits. Two flood families
compute port connectivity and row visibility once. A final stage reads
them with the original ports. Only the label and port orders are inputs. -/
namespace ATSPCore.Emit
open Circuit Finset Form

namespace GuardBits
variable {V I : Type}
def row (u : V) : Guard.Port V I := .inl u
def col (v : V) : Guard.Port V I := .inr (.inl v)
def act (i : I) : Guard.Port V I := .inr (.inr (.inl i))
def link (e : I × I) : Guard.Port V I := .inr (.inr (.inr (.inl e)))
def pin (e : V × V) : Guard.Port V I := .inr (.inr (.inr (.inr (.inl e))))
def fix (v : V) : Guard.Port V I := .inr (.inr (.inr (.inr (.inr (.inl v)))))
def opt (v : V) (o : Option I) : Guard.Port V I :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (v,o)))))))
def tgt (v u : V) : Guard.Port V I := .inr (.inr (.inr (.inr (.inr (.inr (.inr (v,u)))))))
end GuardBits

open GuardBits

variable {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I] {L : ℕ}

/-- Ports joined by a link in either direction, starting from each port. -/
def joinReach : Reach (Guard.Port V I) I I :=
  ⟨fun _ _ => lit true,fun f k => lit (decide (f = k)),
    fun _ j k => either (port (link (j,k))) (port (link (k,j)))⟩

/-- Rows reached from the emitters of each port, possibly through one pin. -/
def sightReach (ov : Order V) : Reach (Guard.Port V I) I V :=
  ⟨fun _ k => port (fix k),
    fun i v => anyIn (fun u => both (port (fix u)) (both (port (opt u (some i)))
      (either (port (tgt u v)) (anyIn (fun z => both (port (tgt u z)) (port (pin (z,v)))) ov.items))))
      ov.items,
    fun _ j k => both (port (opt j none)) (port (tgt j k))⟩

abbrev Seen (V I : Type) := Guard.Port V I ⊕ ((I × I) ⊕ (I × V))

def inp (p : Guard.Port V I) : Form (Seen V I) := port (.inl p)
def joined (i j : I) : Form (Seen V I) := port (.inr (.inl (i,j)))
def sees (i : I) (v : V) : Form (Seen V I) := port (.inr (.inr (i,v)))

def treeBit (ov : Order V) (oi : Order I) : Form (Seen V I) :=
  both (allIn (fun i => imp (inp (act i)) (allIn (fun j => imp (inp (act j)) (joined i j)) oi.items))
      oi.items)
    (allIn (fun e : V × V => imp (inp (pin e)) (both (both (inp (col e.1)) (neg (inp (row e.1))))
      (both (inp (row e.2)) (neg (inp (col e.2)))))) (ov.pairs ov).items)

def linkBit (ov : Order V) (oi : Order I) : Form (Seen V I) :=
  both (allIn (fun v => imp (inp (fix v)) (inp (row v))) ov.items)
    (both (allIn (fun i => imp (inp (act i))
        (anyIn (fun u => both (inp (fix u)) (inp (opt u (some i)))) ov.items)) oi.items)
      (allIn (fun e : I × I => imp (inp (link e))
        (anyIn (fun v => both (sees e.1 v) (inp (opt v (some e.2)))) ov.items)) (oi.pairs oi).items))

def verdict (ov : Order V) (oi : Order I) (o : Bool) : Form (Seen V I) :=
  if o then linkBit ov oi else treeBit ov oi

/-- The generated guard program. -/
def guardNet (ov : Order V) (oi : Order I) : Net (Guard.Port V I) Bool :=
  (((joinReach (V := V)).net oi oi (Fintype.card I)).carry
    (((sightReach ov).net oi ov (Fintype.card V)).rename Sum.inl)).chain
    (assemble (verdict ov oi) [false,true])

lemma guardNet_run (ov : Order V) (oi : Order I) (x : Guard.Port V I → Bool) (o : Bool) :
    (guardNet ov oi).run x o = (verdict ov oi o).val (Sum.elim x (Sum.elim
      ((joinReach (V := V)).net oi oi (Fintype.card I) |>.run x)
      ((sightReach ov).net oi ov (Fintype.card V) |>.run x))) := by
  rw [guardNet,Net.chain_run,Net.carry_run,Net.rename_run,
    run _ _ (fun o => by cases o <;> simp)]
  rfl

section Semantics
open Guard (input encode Guess)
variable (ov : Order V) (oi : Order I) (d : Guess V I L)

section Ports
omit [DecidableEq V] [DecidableEq I]
variable {u v : V} {i : I} {e : I × I} {q : V × V} {o : Option I}
@[simp] lemma in_row : input d (row u) = true ↔ u ∈ d.P.R := by simp [input,encode,GuardBits.row]
@[simp] lemma in_col : input d (col v) = true ↔ v ∈ d.P.U := by simp [input,encode,GuardBits.col]
@[simp] lemma in_act : input d (act i) = true ↔ i ∈ d.A := by simp [input,encode,GuardBits.act]
@[simp] lemma in_link : input d (link e) = true ↔ e ∈ d.W := by simp [input,encode,GuardBits.link]
@[simp] lemma in_pin : input d (pin q) = true ↔ q ∈ d.B := by simp [input,encode,GuardBits.pin]
@[simp] lemma in_fix : input d (fix v) = true ↔ v ∈ d.f.H := by simp [input,encode,GuardBits.fix]
@[simp] lemma in_opt : input d (opt v o) = true ↔ d.f.r v = o := by simp [input,encode,GuardBits.opt]
@[simp] lemma in_tgt : input d (tgt v u) = true ↔ d.f.t v = u := by simp [input,encode,GuardBits.tgt]
end Ports

omit [DecidableEq V] in
theorem join_run (i j : I) :
    ((joinReach (V := V)).net oi oi (Fintype.card I)).run (input d) (i,j) = true ↔
      j ∈ reach univ (fun k => i = k) (adjacent d.W) := by
  rw [Reach.net_reach]
  have a : (joinReach (V := V)).area (input d) i = univ := by
    ext k
    simp [Reach.area,joinReach]
  have s : (joinReach (V := V)).seeds (input d) i = fun k => i = k := by
    funext k
    simp [Reach.seeds,joinReach]
  have e : (joinReach (V := V)).arcs (input d) i = adjacent d.W := by
    funext j k
    simp [Reach.arcs,joinReach,adjacent]
  rw [a,s,e]

theorem sight_run (i : I) (v : V) :
    ((sightReach ov).net oi ov (Fintype.card V)).run (input d) (i,v) = true ↔
      v ∈ Guard.seen d i := by
  rw [Reach.net_reach]
  have a : (sightReach ov).area (input d) i = d.f.H := by
    ext k
    simp [Reach.area,sightReach]
  have s : (sightReach (I := I) ov).seeds (input d) i =
      fun v => ∃ u ∈ d.f.H, d.f.r u = some i ∧ (d.f.t u = v ∨ (d.f.t u,v) ∈ d.B) := by
    funext v
    apply propext
    simp only [Reach.seeds,sightReach,val_anyIn,val_both,val_port,val_either,in_fix,in_opt,
      in_tgt,in_pin]
    constructor
    · rintro ⟨u,-,h,r,t|⟨z,-,e,p⟩⟩
      · exact ⟨u,h,r,.inl t⟩
      exact ⟨u,h,r,.inr (e ▸ p)⟩
    rintro ⟨u,h,r,t|p⟩
    · exact ⟨u,ov.full u,h,r,.inl t⟩
    exact ⟨u,ov.full u,h,r,.inr ⟨_,ov.full _,rfl,p⟩⟩
  have e : (sightReach (I := I) ov).arcs (input d) i = fun a b => d.f.r a = none ∧ d.f.t a = b := by
    funext j k
    apply propext
    simp [Reach.arcs,sightReach]
  rw [a,s,e]
  rfl

theorem tree_bit : (guardNet ov oi).run (input d) false = true ↔ Stream.treeTest d.P d.A d.W d.B := by
  rw [guardNet_run]
  simp only [verdict,Bool.false_eq_true,ite_false,treeBit,val_both,val_allIn,val_imp,inp,joined,
    val_port,Sum.elim_inl,Sum.elim_inr,join_run,in_act,in_pin,in_col,in_row,val_neg]
  simp only [Stream.treeTest,small_size d.links,small_size d.pins,true_and,joins,Proper,
    Parts.exits,Parts.sinks,mem_sdiff]
  constructor
  · rintro ⟨c,p⟩
    refine ⟨fun i hi j hj => c i (oi.full i) hi j (oi.full j) hj,fun b hb => ?_⟩
    have := p b ((ov.pairs ov).full b) hb
    exact ⟨⟨this.1.1,this.1.2⟩,⟨this.2.1,this.2.2⟩⟩
  rintro ⟨c,p⟩
  refine ⟨fun i _ hi j _ hj => c i hi j hj,fun b _ hb => ?_⟩
  have := p b hb
  exact ⟨⟨this.1.1,this.1.2⟩,⟨this.2.1,this.2.2⟩⟩

theorem link_bit :
    (guardNet ov oi).run (input d) true = true ↔ Stream.linkTest d.P d.A d.W d.B L d.f := by
  rw [guardNet_run]
  simp only [verdict,ite_true,linkBit,val_both,val_allIn,val_imp,val_anyIn,inp,sees,val_port,
    Sum.elim_inl,Sum.elim_inr,sight_run,in_fix,in_row,in_act,in_opt,in_link]
  simp only [Stream.linkTest,Guard.setting_size d.rows,true_and,subset_iff]
  constructor
  · rintro ⟨s,p,f⟩
    refine ⟨fun v hv => s v (ov.full v) hv,fun i hi => ?_,fun e he => ?_⟩
    · obtain ⟨u,-,h,r⟩ := p i (oi.full i) hi
      exact ⟨u,h,r⟩
    obtain ⟨v,-,h,r⟩ := f e ((oi.pairs oi).full e) he
    exact ⟨v,h,r⟩
  rintro ⟨s,p,f⟩
  refine ⟨fun v _ hv => s hv,fun i _ hi => ?_,fun e _ he => ?_⟩
  · obtain ⟨u,h,r⟩ := p i hi
    exact ⟨u,ov.full u,h,r⟩
  obtain ⟨v,h,r⟩ := f e he
  exact ⟨v,ov.full v,h,r⟩

end Semantics

end ATSPCore.Emit

namespace ATSPCore.Emit
open Circuit Finset Form GuardBits

/-- Instructions in the generated guard program. -/
def guardGates (n a : ℕ) :=
  a*a*(1+1+1) + a*(a*a*(1+a*(1+2)+2)) + (a*n*(0+n*(2*n+4)+1) + n*(a*n*(0+n*(1+2)+2))) +
    ((a*(2*a+3)+1 + (n*n*7+1) + 1) + ((2*n+1) + ((a*(2*n+2)+1) + (a*a*(2*n+2)+1) + 1) + 1))

variable {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]

local notation "n" => Fintype.card V
local notation "a" => Fintype.card I

theorem guard_count (ov : Order V) (oi : Order I) :
    (guardNet ov oi).ops.length ≤ guardGates n a := by
  have j := (joinReach (V := V)).net_length oi oi a (cu := 1) (cs := 1) (ce := 1)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)
  have seed (i : I) (v : V) : ((sightReach ov).seed i v).size ≤ n*(2*n+4) := by
    have z (u : V) := size_anyIn (f := fun z : V => both (port (tgt u z) : Form (Guard.Port V I))
      (port (pin (z,v)))) (k := 1) (fun _ => by simp) ov.items
    have t := size_anyIn (f := fun u => both (port (fix u) : Form (Guard.Port V I))
      (both (port (opt u (some i))) (either (port (tgt u v))
        (anyIn (fun z => both (port (tgt u z)) (port (pin (z,v)))) ov.items)))) (k := 2*n+3)
      (fun u => by
        have := z u
        rw [ov.count] at this
        simp only [size_both,size_port,size_either] at this ⊢
        linarith) ov.items
    rw [ov.count] at t
    simp only [sightReach]
    linarith
  have s := (sightReach (I := I) ov).net_length oi ov n (cu := 0)
    (cs := n*(2*n+4)) (ce := 1) (fun _ _ => le_rfl) seed (fun _ _ _ => le_rfl)
  have tree : (treeBit ov oi).size ≤ a*(2*a+3)+1 + (n*n*7+1) + 1 := by
    have c := size_allIn (f := fun i => imp (inp (V := V) (act i))
      (allIn (fun j => imp (inp (act j)) (joined i j)) oi.items)) (k := 2*a+2) (fun i => by
        have := size_allIn (f := fun j => imp (inp (V := V) (act j)) (joined i j)) (k := 1)
          (fun _ => by simp [inp,joined]) oi.items
        rw [oi.count] at this
        simp only [size_imp,inp,size_port] at this ⊢
        linarith) oi.items
    have p := size_allIn (f := fun e : V × V => imp (inp (I := I) (pin e))
      (both (both (inp (col e.1)) (neg (inp (row e.1)))) (both (inp (row e.2)) (neg (inp (col e.2))))))
      (k := 6) (fun _ => by simp [inp]) (ov.pairs ov).items
    rw [oi.count] at c
    rw [Order.count,Fintype.card_prod] at p
    simp only [treeBit,size_both]
    linarith
  have link : (linkBit ov oi).size ≤
      (2*n+1) + ((a*(2*n+2)+1) + (a*a*(2*n+2)+1) + 1) + 1 := by
    have u := size_allIn (f := fun v => imp (inp (I := I) (fix v)) (inp (row v))) (k := 1)
      (fun _ => by simp [inp]) ov.items
    have p := size_allIn (f := fun i => imp (inp (V := V) (act i))
      (anyIn (fun u => both (inp (fix u)) (inp (opt u (some i)))) ov.items)) (k := 2*n+1)
      (fun i => by
        have := size_anyIn (f := fun u => both (inp (I := I) (fix u)) (inp (opt u (some i))))
          (k := 1) (fun _ => by simp [inp]) ov.items
        rw [ov.count] at this
        simp only [size_imp,inp,size_port] at this ⊢
        linarith) oi.items
    have f := size_allIn (f := fun e : I × I => imp (inp (V := V) (link e))
      (anyIn (fun v => both (sees e.1 v) (inp (opt v (some e.2)))) ov.items)) (k := 2*n+1)
      (fun e => by
        have := size_anyIn (f := fun v => both (sees (V := V) e.1 v) (inp (opt v (some e.2))))
          (k := 1) (fun _ => by simp [inp,sees]) ov.items
        rw [ov.count] at this
        simp only [size_imp,inp,size_port] at this ⊢
        linarith) (oi.pairs oi).items
    rw [ov.count] at u
    rw [oi.count] at p
    rw [Order.count,Fintype.card_prod] at f
    simp only [linkBit,size_both]
    linarith
  have v : (assemble (verdict ov oi) [false,true]).ops.length =
      (treeBit ov oi).size + (linkBit ov oi).size := by
    rw [assemble_length]
    simp [verdict]
  rw [guardNet,Net.chain_length,Net.carry_length,Net.rename_length,v]
  unfold guardGates
  linarith

theorem gates_fit (k m : ℕ) : guardGates k m + 2 ≤ Guard.guardFee k m := by
  have aa : m ≤ m*m := Nat.le_mul_self m
  have nn : k*k ≤ k*k*(k*k) := Nat.le_mul_self (k*k)
  have n1 : k ≤ k*k := Nat.le_mul_self k
  have h1 : m*(k*k*k) ≤ m*m*(k*k*k) := Nat.mul_le_mul_right _ aa
  have h2 : m*(k*k) ≤ m*m*(k*k) := Nat.mul_le_mul_right _ aa
  have h3 : m*m*(k*k) ≤ m*m*(k*k*(k*k)) := Nat.mul_le_mul_left _ nn
  have h4 : m*k ≤ m*(k*k) := Nat.mul_le_mul_left _ n1
  have z1 := Nat.zero_le (m*m*m*m*m)
  have z2 := Nat.zero_le (m*m*m*m)
  have z3 := Nat.zero_le (m*m*(k*k*k))
  have z4 := Nat.zero_le (m*m*(k*k*(k*k)))
  have z5 := Nat.zero_le (k*k)
  unfold guardGates Guard.guardFee Guard.treeFee Guard.linkFee Guard.joinFee Guard.pinFee
    Guard.paidFee Guard.forcedFee Guard.sightFee floodFee floodStep Guard.seedFee
  linarith

/-- The generated program meets the guard contract of the kit. -/
theorem guard_program (ov : Order V) (oi : Order I) (L : ℕ) (d : Guard.Guess V I L) :
    let r := fire (guardNet ov oi) (Guard.input d)
    (r.value false = true ↔ Stream.treeTest d.P d.A d.W d.B) ∧
    (r.value true = true ↔ Stream.linkTest d.P d.A d.W d.B L d.f) ∧
    r.ticks ≤ Guard.guardFee (Fintype.card V) (Fintype.card I) ∧
    r.peak ≤ Guard.guardFee (Fintype.card V) (Fintype.card I) := by
  dsimp only
  rw [fire_exact,Fintype.card_bool]
  have le := (Nat.add_le_add_right (guard_count ov oi) 2).trans (gates_fit _ _)
  exact ⟨tree_bit ov oi d,link_bit ov oi d,le,le⟩

end ATSPCore.Emit
