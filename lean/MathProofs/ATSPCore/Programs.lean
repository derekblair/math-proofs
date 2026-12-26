import MathProofs.ATSPCore.CodeBits
import MathProofs.ATSPCore.PricePins

/-! Count program storage separately from working registers. A fixed
set of eight nets suffices at each dimension, regardless of the cut. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def EncodableIn (X : Type) (k : ℕ) :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ k ∧
    ∃ code : X → J → Bool, Function.Injective code

lemma nets (I X : Type) [Fintype I] [Fintype X] (k : ℕ) :
    EncodableIn {c : Net I X // c.ops.length ≤ k} (netSize (Fintype.card I) (Fintype.card X) k) :=
  ⟨ImageBits I X k,inferInstance,(image_size ..).le,fun v => image k v.val,
    fun c d e => Subtype.ext (image_unique c.property d.property e)⟩

lemma EncodableIn.pair (h : EncodableIn X n) (g : EncodableIn Y m) : EncodableIn (X × Y) (n+m) := by
  obtain ⟨A,fa,la,c,ec⟩ := h
  obtain ⟨B,fb,lb,d,ed⟩ := g
  refine ⟨A ⊕ B,inferInstance,?_,fun z => Sum.elim (c z.1) (d z.2),?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add la lb
  intro p q e
  exact Prod.ext (ec (funext fun i => congrFun e (.inl i)))
    (ed (funext fun i => congrFun e (.inr i)))

lemma EncodableIn.via (h : EncodableIn X n) (f : Y → X) (e : Function.Injective f) :
    EncodableIn Y n := by
  obtain ⟨A,fa,la,c,ec⟩ := h
  exact ⟨A,fa,la,c ∘ f,ec.comp e⟩

def unitSize (b : ℕ) := netSize ((b+2)+(b+2)) (b+2) (scalarGates b)
def arithmeticSize (b : ℕ) := unitSize b + unitSize b

theorem arithmetic_size (b : ℕ) : EncodableIn (Arithmetic b) (arithmeticSize b) := by
  have h := nets (Lane b ⊕ Lane b) (Lane b) (scalarGates b)
  rw [Fintype.card_sum] at h
  simp only [Lane,Fintype.card_option,Fintype.card_fin] at h
  apply (h.pair h).via (fun c => (⟨c.plus,c.addSize⟩,⟨c.least,c.minSize⟩))
  rintro ⟨u,v,_,_,_,_⟩ ⟨r,s,_,_,_,_⟩ e
  simp only [Prod.mk.injEq,Subtype.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  rfl

def guardPorts (n a : ℕ) := n+(n+(a+(a*a+(n*n+(n+(n*(a+1)+n*n))))))

def programSize (n a b : ℕ) :=
  netSize (guardPorts n a) 2 (Guard.guardFee n a) +
    (netSize (Chip.portCount n a b) (money n b+2) (Chip.matchGates n a b) +
      (arithmeticSize (money n b) + (arithmeticSize (pathWidth n b) + arithmeticSize (outWidth n b))))

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

lemma test_size (c : Kit V I b L) : c.test.ops.length ≤ Guard.guardFee N₀ A₀ := by
  let g : Guard.Guess V I L := ⟨⟨∅,∅⟩,∅,∅,∅,start V I,
    small_complete _ (by simp),small_complete _ (by simp),start_mem _⟩
  have h := (c.guards g).2.2.1
  rw [fire_exact] at h
  exact (Nat.le_add_right ..).trans h

theorem program_size : EncodableIn (Kit V I b L) (programSize N₀ A₀ b) := by
  have a := nets (Guard.Port V I) Bool (Guard.guardFee N₀ A₀)
  have d := nets (Chip.Port V I b) (Lane (money N₀ b)) (Chip.matchGates N₀ A₀ b)
  rw [Chip.port_count] at d
  simp only [Lane,Fintype.card_option,Fintype.card_fin] at d
  simp only [Guard.Port,Fintype.card_bool,Fintype.card_sum,Fintype.card_prod,Fintype.card_option] at a
  have rest := (arithmetic_size (money N₀ b)).pair
    ((arithmetic_size (pathWidth N₀ b)).pair (arithmetic_size (outWidth N₀ b)))
  apply (a.pair (d.pair rest)).via (fun c =>
    (⟨c.test,test_size c⟩,⟨c.matchNet,c.bounded⟩,c.small,c.path,c.big))
  rintro ⟨t,m,r,u,v,_,_,_,_⟩ ⟨t',m',r',u',v',_,_,_,_⟩ e
  simp only [Prod.mk.injEq,Subtype.mk.injEq] at e
  obtain ⟨rfl,he,rfl,rfl,rfl⟩ := e
  have : m = m' := congrArg Subtype.val he
  subst m'
  rfl

end ATSPCore.Meter
