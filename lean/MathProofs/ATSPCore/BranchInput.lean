import MathProofs.ATSPCore.MatchOutput
import MathProofs.ATSPCore.Ports

/-! The matching circuit receives masks and a row prescription as data. No table of precomputed edge costs is needed. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

variable {I : Type}

lemma fit_of_bound {z : ℤ} (h : |z| ≤ 2^b) : fits z (b+1) := by
  have := abs_le.mp h
  have : 0 < (2:ℤ)^b := by positivity
  rw [fits,pow_succ]
  omega

structure Branch (V I : Type) (b : ℕ) where
  N : Network V I
  P : Parts V
  A : Finset I
  locked : Finset V
  opt : V → Option I
  tgt : V → V
  square : P.R.card = P.U.card
  rate : Bounded N (2^b)

abbrev Port (V I : Type) (b : ℕ) := Address V I (b+1) ⊕ V × V ⊕ V ⊕ V ⊕ I ⊕ V ⊕
  V × Option I ⊕ V × V

def Branch.instanceOf (j : Branch V I b) : Instance V I (b+1) :=
  ⟨j.N,j.N.price,fun u v => fit_of_bound (j.rate.2 u v).1,
   fun u i => fit_of_bound ((j.rate.2 u u).2 i).1,
   fun i v => fit_of_bound ((j.rate.2 v v).2 i).2⟩

noncomputable def broadcast (data : Address V I (b+1) → Bool) (direct : V → V → Bool) (P : Parts V) (A : Finset I)
    (locked : Finset V) (opt : V → Option I) (tgt : V → V) : Port V I b → Bool
  | .inl a => data a
  | .inr (.inl (u,v)) => direct u v
  | .inr (.inr (.inl u)) => decide (u ∈ P.R)
  | .inr (.inr (.inr (.inl u))) => decide (u ∈ P.U)
  | .inr (.inr (.inr (.inr (.inl i)))) => decide (i ∈ A)
  | .inr (.inr (.inr (.inr (.inr (.inl u))))) => decide (u ∈ locked)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (u,o))))))) => decide (o = opt u)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (u,v))))))) => decide (v = tgt u)

noncomputable def pins (j : Branch V I b) := broadcast (fields j.instanceOf) (fun x y => decide (j.N.direct x y)) j.P j.A j.locked j.opt j.tgt

abbrev wires (V I : Type) (b : ℕ) := given (pins (V := V) (I := I) (b := b))

def rates : Inputs (wires V I b) (b+1) Branch.N (fun x => x.N.price) := by
  constructor
  · intro u v
    refine ⟨fun z => z.instanceOf.price u v,fun i hi => ?_⟩
    exact ⟨.inl (.inl (u,v,⟨i,Nat.lt_succ_of_le hi⟩)),by ext; simp only [pins,broadcast,fields,Branch.instanceOf]; exact decide_eq_true_iff⟩
  · intro u i
    refine ⟨fun z => z.instanceOf.row u i,fun j hj => ?_⟩
    exact ⟨.inl (.inr (.inl (u,i),some ⟨j,Nat.lt_succ_of_le hj⟩)),
      by ext; simp only [pins,broadcast,fields,Branch.instanceOf]; exact decide_eq_true_iff⟩
  · intro i v
    refine ⟨fun z => z.instanceOf.col i v,fun j hj => ?_⟩
    exact ⟨.inl (.inr (.inr (i,v),some ⟨j,Nat.lt_succ_of_le hj⟩)),
      by ext; simp only [pins,broadcast,fields,Branch.instanceOf]; exact decide_eq_true_iff⟩
  · exact fun u i => ⟨.inl (.inr (.inl (u,i),none)),by ext; simp only [pins,broadcast,fields,Branch.instanceOf]; exact decide_eq_true_iff⟩
  · exact fun i v => ⟨.inl (.inr (.inr (i,v),none)),by ext; simp only [pins,broadcast,fields,Branch.instanceOf]; exact decide_eq_true_iff⟩

def rowPort (u : V) : (wires V I b).At (fun j => u ∈ j.P.R) :=
  ⟨.inr (.inr (.inl u)),by ext; simp [pins,broadcast]⟩

def colPort (v : V) : (wires V I b).At (fun j => v ∈ j.P.U) :=
  ⟨.inr (.inr (.inr (.inl v))),by ext; simp [pins,broadcast]⟩

def portCount (n a b : ℕ) :=
  inputBits n a (b+1)+(n*n+(n+(n+(a+(n+(n*(a+1)+n*n))))))

theorem port_count [Fintype V] [Fintype I] :
    Fintype.card (Port V I b) = portCount (Fintype.card V) (Fintype.card I) b := by
  simp only [Port,portCount,Fintype.card_sum,inputBits,Fintype.card_fin,Fintype.card_prod,Fintype.card_option]

end ATSPCore.Chip
