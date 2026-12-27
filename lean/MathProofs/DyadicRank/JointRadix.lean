import MathProofs.DyadicRank.JointBank
import MathProofs.DyadicRank.JointDigit

/-! Mixed-radix reconstruction for a family of targets on the same
screened primes. The feed opens the host once. The seed and modulus
product are outside the map over the coordinates, even for an empty family. -/
noncomputable section
namespace DyadicRank.Radix.Joint
open PrimeTape (Entry)
variable {I W : Type} {b k : ℕ}

structure Reply (I W : Type) where
  point : I → ℕ × ℕ
  opening : ℕ
  work : W

abbrev Feed (I W : Type) := Entry → W → Reply I W

structure Slot where
  value : ℕ
  columns : ℕ
  queries : ℕ

structure Frame (I W : Type) where
  modulus : ℕ
  slots : I → Slot
  work : W
  openings : ℕ
  common : ℕ

def start (I : Type) (w : W) : Frame I W :=
  ⟨1,fun _ => ⟨0,0,0⟩,w,0,0⟩

def adjust (b k m q : ℕ) (c : Seed) (a : Slot) (y : ℕ × ℕ) : Slot :=
  let d := localDigit b k q c a.value y.1
  let t := Wide.multiply k m b d.1
  let x := Bits.adc k a.value t.1 0
  ⟨x.1,a.columns+d.2+t.2+x.2,a.queries+y.2⟩

def update (b k B : ℕ) (f : Feed I W) (q : Entry) (s : Frame I W) : Frame I W :=
  let y := f q s.work
  let c := seed b k B s.modulus q.val
  let m := Wide.multiply k s.modulus (b+1) q.val
  ⟨m.1,fun i => adjust b k s.modulus q.val c (s.slots i) (y.point i),
    y.work,s.openings+y.opening,s.common+(c.columns+m.2)⟩

/-- Restore the full scalar charge for comparison with Radix.step. -/
def view (s : Frame I W) (i : I) : State :=
  ⟨s.modulus,(s.slots i).value,(s.slots i).columns+s.common⟩

theorem update_view (b k B : ℕ) (f : Feed I W) (q : Entry) (s : Frame I W) (i : I) :
    view (update b k B f q s) i =
      step b k B q.val ((f q s.work).point i).1 (view s i) := by
  have join (x y a c d m t : ℕ) :
      x+a+c+d+(y+(t+m)) = x+y+(a+t)+c+d+m := by omega
  simp only [view,update,adjust,step,digit_split,join]

def scan (b k B : ℕ) (f : Feed I W) (w : W) (qs : List ℕ) :=
  qs.foldr (dispatch (update b k B f)) (start I w)

theorem scan_cons (b k B : ℕ) (f : Feed I W) (w : W) (q : ℕ) (hp : q.Prime)
    (qs : List ℕ) :
    scan b k B f w (q::qs) = update b k B f ⟨q,hp⟩ (scan b k B f w qs) := by
  simp only [scan,List.foldr_cons,dispatch_prime _ q hp]

/-- Each call preserves the workspace invariant, costs at most H to
open the host and at most C per requested value after opening. -/
def Good (ok : W → Prop) (f : Feed I W) (z : I → ℤ) (H C : ℕ) (q : Entry) : Prop :=
  ∀ a, ok a →
    let y := f q a
    ok y.work ∧ y.opening ≤ H ∧
      ∀ i, (y.point i).1 = (z i : ZMod q.val).val ∧ (y.point i).2 ≤ C

def residue (z : ℤ) (q : ℕ) := (z : ZMod q).val

variable {f : Feed I W} {ok : W → Prop} {w : W} {z : I → ℤ} {H C : ℕ}

theorem scan_spec (B : ℕ) (hw : ok w) (qs : List ℕ) (hk : qs.prod < 2^k)
    (hB : B < 2^k) (co : qs.Pairwise Nat.Coprime)
    (hf : ∀ q ∈ qs, q.Prime ∧ q ≤ 2^b ∧ ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩) :
    let s := scan b k B f w qs
    ok s.work ∧ s.openings ≤ qs.length*H ∧
      s.modulus = qs.prod ∧ s.common = qs.length*commonFee b k ∧
      ∀ i, view s i = accumulate b k B (residue (z i)) qs ∧
        (s.slots i).queries ≤ qs.length*C := by
  induction qs with
  | nil => simp [scan,start,view,accumulate,hw]
  | cons q qs ih =>
    obtain ⟨hp,hb,hg⟩ := hf q List.mem_cons_self
    obtain ⟨hcq,hco⟩ := List.pairwise_cons.mp co
    rw [List.prod_cons] at hk
    have ht := (Nat.le_mul_of_pos_left qs.prod hp.pos).trans_lt hk
    let s := scan b k B f w qs
    obtain ⟨ho,ha,hm,hd,hi⟩ := ih ht hco (fun p h => hf p (List.mem_cons_of_mem _ h))
    obtain ⟨hy,hc,he⟩ := hg hp s.work ho
    have hq : q < 2^(b+1) := by rw [pow_succ]; have := hp.pos; omega
    have hm' : s.modulus = qs.prod := hm
    letI : Fact q.Prime := ⟨hp⟩
    have hcop : q.Coprime s.modulus := by
      rw [hm',Nat.coprime_list_prod_right_iff]
      exact hcq
    have hseed := seed_spec b k B s.modulus hb hB (hm'.trans_lt ht) hcop
    have hu : Wide.multiply k s.modulus (b+1) q = (q*qs.prod,productFee b k) := by
      rw [hm']
      exact (Wide.multiply_spec _ _ _ _ ht hq ((Nat.mul_comm qs.prod q).trans_lt hk)).trans
        (Prod.ext (Nat.mul_comm qs.prod q) rfl)
    rw [scan_cons _ _ _ _ _ _ hp,List.length_cons,List.prod_cons]
    refine ⟨hy,?_,congrArg Prod.fst hu,?_,fun i => ⟨?_,?_⟩⟩
    · exact (Nat.add_le_add ha hc).trans_eq (Nat.succ_mul _ _).symm
    · have hs : (seed b k B s.modulus q).columns +
          (Wide.multiply k s.modulus (b+1) q).2 = commonFee b k :=
        congrArg₂ Nat.add (congrArg Seed.columns hseed) (congrArg Prod.snd hu)
      exact (congrArg₂ Nat.add hd hs).trans (Nat.succ_mul _ _).symm
    · have hyi : ((f ⟨q,hp⟩ (scan b k B f w qs).work).point i).1 = residue (z i) q :=
        (he i).1
      rw [update_view,(hi i).1,hyi,accumulate]
    · exact (Nat.add_le_add (hi i).2 (he i).2).trans_eq (Nat.succ_mul _ _).symm

end DyadicRank.Radix.Joint
