import MathProofs.PolyspacePoset.Block

/-! Transport the four-bit inequalities by the incidence map. A pair
occupies the first two coordinates, with both remaining bits cleared. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α]

abbrev Bit (α : Type) := Finset α → Bool
def atLabel (a : α) : Bit α := fun S => decide (a ∈ S)
def blank : Bit α := fun _ => false

def reads (i j k l : Bit α) (S : Finset α) : Mask := (i S,j S,k S,l S)

theorem bit_count (X Q : Finset α) (h : Q ⊆ X) :
    (∑ x ∈ X, (atLabel x Q).toNat) = Q.card := by
  have eq : X.filter (· ∈ Q) = Q := by ext x; simp; exact fun m => h m
  have one (x : α) : (atLabel x Q).toNat = if x ∈ Q then 1 else 0 := by
    by_cases k : x ∈ Q <;> simp [atLabel,k]
  simp only [one,← sum_filter,eq,sum_const,smul_eq_mul,mul_one]

variable [PartialOrder α] [DecidableLT α]

def Direction (u v : Bit α) := ∀ b : Bool, ∃ e : Bool, ∀ Q I : Finset α,
  Closed b Q I → obey e (u Q) (v Q) (u I) (v I) = true

omit [DecidableLT α] in
theorem directed {x y : α} (h : x < y ∨ y < x) : Direction (atLabel x) (atLabel y) := by
  intro b
  have e : precedes b x y ∨ precedes b y x := by
    cases b
    · exact h
    · exact h.symm
  rcases e with e|e
  · refine ⟨true,fun Q I k => ?_⟩
    simp [obey,atLabel]
    grind
  · refine ⟨false,fun Q I k => ?_⟩
    simp [obey,atLabel]
    grind

omit [DecidableLT α] [DecidableEq α] in
theorem trailing (u : Bit α) : Direction u blank :=
  fun _ => ⟨true,fun _ _ _ => by simp [obey,blank]⟩

theorem embed (X : Finset α) (u v w z : Bit α)
    (ab : Direction u v) (bc : Direction v w) (cd : Direction w z)
    (zero : reads u v w z ∅ = (false,false,false,false))
    (mono : ∀ I Q : Finset α, I ⊆ Q →
      (u I = true → u Q = true) ∧ (v I = true → v Q = true) ∧
      (w I = true → w Q = true) ∧ (z I = true → z Q = true))
    (count : ∀ Q ⊆ X, ones (reads u v w z Q) = Q.card)
    (inj : ∀ I ⊆ X, ∀ J ⊆ X, reads u v w z I = reads u v w z J → I = J) :
    Block X ((credits (reads u v w z X) : ℚ) / 315) := by
  let R := reads u v w z
  let W := fun I => (credits (R I) : ℚ) / 315
  refine ⟨W,⟨fun _ => by unfold W; positivity,by norm_num [W,R,zero,credits],?_⟩,le_rfl⟩
  intro Q h b
  obtain ⟨e,he⟩ := ab b
  obtain ⟨f,hf⟩ := bc b
  obtain ⟨g,hg⟩ := cd b
  have k := four_bound e f g (R Q)
  rw [count Q h] at k
  apply le_trans _ k
  refine sum_le_sum_of_injOn R ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro I hi J hj eq
    exact inj _ ((mem_powerset.mp hi).trans h) _ ((mem_powerset.mp hj).trans h) eq
  · intro s _
    exact List.mem_toFinset.mpr (mask_exists s)
  intro I hi
  rw [pay]
  split
  next c =>
    obtain ⟨a,d,i,j⟩ := mono I Q (mem_powerset.mp hi)
    have valid : permit e f g (R Q) (R I) = true := by
      simp [permit,R,reads,he Q I c,hf Q I c,hg Q I c]
      grind
    simp only [flow,ite_eq_left valid,W,le_refl]
  next => positivity

theorem pair_block {a b : α} (h : a < b) : Block {a,b} (2/3) := by
  have ab := h.ne
  have t := embed {a,b} (atLabel a) (atLabel b) blank blank (directed (.inl h))
    (trailing _) (trailing _) (by simp [reads,atLabel,blank])
    (by intro I Q sub; simp [atLabel,blank]; exact ⟨@sub a,@sub b⟩)
    (by
      intro Q sub
      simpa [ones,reads,blank,ab] using bit_count {a,b} Q sub)
    (by
      intro I hi J hj e
      simp [reads,atLabel] at e
      ext x
      simp only [subset_iff,mem_insert,mem_singleton] at hi hj
      grind)
  rw [show (2/3:ℚ) = 210/315 by norm_num]
  simpa [reads,atLabel,blank,credits] using t

theorem path_block {a b c d : α} (ab : a < b ∨ b < a) (bc : b < c ∨ c < b)
    (cd : c < d ∨ d < c) (hn : [a,b,c,d].Nodup) :
    Block {a,b,c,d} (124/315) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  have t := embed {a,b,c,d} (atLabel a) (atLabel b) (atLabel c) (atLabel d)
    (directed ab) (directed bc) (directed cd) (by simp [reads,atLabel])
    (by intro I Q sub; simp [atLabel]; exact ⟨@sub a,@sub b,@sub c,@sub d⟩)
    (by
      intro Q sub
      simpa [ones,reads,hn.1.1,hn.1.2.1,hn.1.2.2,hn.2.1.1,hn.2.1.2,hn.2.2.1,
        add_assoc] using bit_count {a,b,c,d} Q sub)
    (by
      intro I hi J hj e
      simp [reads,atLabel] at e
      ext x
      simp only [subset_iff,mem_insert,mem_singleton] at hi hj
      grind)
  simpa [reads,atLabel,credits] using t

end PolyspacePoset.Volume
