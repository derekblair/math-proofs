import MathProofs.TomarPencil.SignVector

/-! The local dual array. A site carries a pair of coordinates. The
four incidences read the four forms, with independent signs and
translations. On each of the twelve lines the readings are distinct. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

abbrev Paint := Cell → Col → Bool
abbrev Tint := Cell → Col → Ix
abbrev State := Cell → Cell

def coeff (b : Bool) : Ix := if b then 2 else 1
def neg (b : Bool) (v : Ix) := v * coeff b
def read (S : Paint) (O : Tint) (X : State) (a : Cell) (d : Col) :=
  neg (S a d) (form d (X a)) + O a d

def Legal (S : Paint) (O : Tint) (X : State) : Prop :=
  ∀ d a b, form d a = form d b → read S O X a d = read S O X b d → a = b

def Full (S : Paint) (O : Tint) : Prop := ∀ p u, ∃ X, Legal S O X ∧ X p = u
def Possible (S : Paint) : Prop := ∃ O, Full S O

def addr (d : Col) (k : Ix) := 3*d.val + k.val
def site (d : Col) (k t : Ix) : Cell :=
  if d = 0 then (k,t) else (t,k - (modI (d.val-1))*t)

theorem on_line : ∀ d k t, form d (site d k t) = k := by decide
theorem sites : ∀ d k t r, site d k t = site d k r → t = r := by decide

def bitPattern (f : ℕ → Bool) (n : ℕ) : ℕ :=
  collect unit ((List.range n).filter f)

theorem bit_pattern {f : ℕ → Bool} {n i : ℕ} (h : i < n) :
    (bitPattern f n).testBit i = f i := by
  rw [Bool.eq_iff_iff,bitPattern,listed,List.mem_filter,List.mem_range]
  simp [h]

def lineAt (i : ℕ) : Line := (⟨i/3%4,by omega⟩,modI i)

theorem at_addr : ∀ d k, lineAt (addr d k) = (d,k) := by decide
theorem addr_lt (d k) : addr d k < 12 := by unfold addr; omega

def orientation (n : ℕ) (d : Col) (k : Ix) := coeff (n.testBit (addr d k))

theorem slopes {S : Paint} {O : Tint} {X : State} (h : Legal S O X) :
    ∃ n < 4096, ∀ d k t,
      read S O X (site d k t) d - read S O X (site d k 0) d = t * orientation n d k := by
  have ex (d k) : ∃ b, ∀ t,
      read S O X (site d k t) d - read S O X (site d k 0) d = t * coeff b := by
    let f (t) := read S O X (site d k t) d
    have g : Function.Injective f := fun a b e =>
      sites _ _ _ _ (h d _ _ ((on_line d k a).trans (on_line d k b).symm) e)
    have a : ∀ x y z : Ix, x ≠ y → x ≠ z → y ≠ z →
        ∃ b, x-x = 0*coeff b ∧ y-x = 1*coeff b ∧ z-x = 2*coeff b := by decide
    obtain ⟨b,u,v,w⟩ := a (f 0) (f 1) (f 2) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide))
    refine ⟨b,fun t => ?_⟩
    rcases three t with rfl|rfl|rfl
    · exact u
    · exact v
    exact w
  choose f g using ex
  let u (i) := f (lineAt i).1 (lineAt i).2
  refine ⟨bitPattern u 12,?_,fun d k t => ?_⟩
  · change bitPattern u 12 < 2^12
    apply Nat.lt_pow_two_of_testBit
    intro i b
    rw [Bool.eq_false_iff,ne_eq,bitPattern,listed,List.mem_filter,List.mem_range]
    exact fun h => Nat.not_lt.mpr b h.1
  rw [orientation,bit_pattern (addr_lt d k)]
  simp only [u,at_addr,g]

end TomarPencil.Uniform.Sign
