import URMPostorderRecords
import URMPostorderTape
import URMPostorderRead
import URMTableRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Post
open URMChoice
variable {b d w : ℕ}

def count (t : Tree b) := total (fun _ => 1) t
def scoreBits (t : Tree b) := Nat.log 2 (total Storage.price t) + 1

/-- All raw entries and all intermediate collections, including the
empty suffix and the completed result, use the same record format. -/
def Local (d w : ℕ) (xs : File b) :=
  Fits d w (attempts b) xs ∧ ∀ i, Fits d w (states b) (collect (xs.drop i))

theorem raw_sound (t : Tree b) :
    Sound (incoming (compile (Polynomial.X : Poly) t)) := by
  intro p hp
  have mem := (keys_collect p.1 _).mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [← table_incoming] at mem
  obtain ⟨q,hq,e⟩ := List.mem_map.mp mem
  rw [← e]
  exact table_good _ t q hq

theorem local_bound (t : Tree b) (hd : count t ≤ d) (hw : total Storage.price t < 2^w) :
    Local d w (incoming (compile (Polynomial.X : Poly) t)) := by
  let xs := incoming (compile (Polynomial.X : Poly) t)
  have small : xs.length ≤ attempts b := incoming_length _ t
  have cheap : Cheap Polynomial.X (budget t) xs := incoming_cost _ t
  have bill : budget t < 2^(branchBits b * d + 1) :=
    (history_power b (count t)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) 1))
  have raw : Storage.Bounded (count t) (total Storage.price t) xs := Storage.raw t
  have good : Sound xs := raw_sound t
  constructor
  · refine ⟨small,fun p hp => ⟨good _ hp,(raw _ hp).1.trans_lt hw,(raw _ hp).2.trans hd,?_⟩⟩
    intro k
    exact ((term_coefficient (cheap _ hp) k).trans_lt bill).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  · intro i
    have below : (collect (xs.drop i)).length ≤ (collect xs).length :=
      collect_mono _ _ (fun _ h => List.mem_of_mem_drop h)
    have size : (collect xs).length ≤ states b := by
      unfold xs
      rw [← table_incoming]
      exact table_length _ t
    have clean : Sound (collect (xs.drop i)) :=
      sound_collect (fun _ h => good _ (List.mem_of_mem_drop h))
    refine ⟨below.trans size,fun p hp => ?_⟩
    have tmp := Storage.suffix raw i p hp
    refine ⟨clean _ hp,tmp.1.trans_lt hw,tmp.2.trans hd,fun k => ?_⟩
    apply (term_coefficient (cheap.partial_collect i p hp) k).trans_lt
    rw [coeffBits,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (small.trans (attempts_power b)))
      (Nat.mul_lt_mul_of_pos_left bill (by positivity))

theorem all_nodes (t : Tree b) (hd : count t ≤ d) (hw : total Storage.price t < 2^w) :
    Postorder.Checked (Local d w) (compile (Polynomial.X : Poly) t) := by
  induction t with
  | empty => exact local_bound .empty hd hw
  | add x t ih =>
    refine ⟨local_bound (.add x t) hd hw,ih ?_ ?_⟩ <;>
      simp only [count,total] at hd hw ⊢ <;> omega
  | drop x t ih =>
    refine ⟨local_bound (.drop x t) hd hw,ih ?_ ?_⟩ <;>
      simp only [count,total] at hd hw ⊢ <;> omega
  | edge x y req allow z t ih =>
    refine ⟨local_bound (.edge x y req allow z t) hd hw,ih ?_ ?_⟩ <;>
      simp only [count,total] at hd hw ⊢ <;> omega
  | join l r hl hr =>
    refine ⟨local_bound (.join l r) hd hw,hl ?_ ?_,hr ?_ ?_⟩ <;>
      simp only [count,total] at hd hw ⊢ <;> omega

def width (t : Tree b) := states b * rowBits b (count t) (scoreBits t)

/-- The result is still stored at the final boundary. This prices the
one bit stack only, without generation of the schedule, conversion
to/from frames, or the work of each transition and collection. -/
theorem table_stack (t : Tree b) :
    let p := compile (Polynomial.X : Poly) t
    let cap := Postorder.rank p + 1
    let check := Local (b := b) (count t) (scoreBits t)
    cap ≤ Nat.log 2 (Postorder.leaves p) + 1 ∧
    (∀ n, Postorder.Fits p n ↔ cap ≤ n) ∧
    Postorder.Run check cap (Postorder.script p) [] [table p] ∧
    ∃ (pack : File b → List Bool) (unpack : List Bool → File b) (q : ℕ),
      (∀ xs, (pack xs).length = width t) ∧
      (∀ xs, Fits (count t) (scoreBits t) (states b) xs → unpack (pack xs) = xs) ∧
      Postorder.interpret (width t) pack unpack (Postorder.script p) [] = some (pack (table p)) ∧
      unpack (pack (table p)) = table p ∧
      Postorder.Replay check pack (cap * width t) (Postorder.script p) [] q (pack (table p)) ∧
      q + 2 * width t = 4 * count t * width t ∧
      URMChoice.eval (probe (key (initial b))) (table p) = solve (Polynomial.X : Poly) t := by
  intro p cap check
  have ok := all_nodes (d := count t) (w := scoreBits t) t le_rfl
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have run : Postorder.Run check cap (Postorder.script p) [] [table p] :=
    Postorder.execute p ok [] (by simp [cap])
  obtain ⟨pack,len,inj⟩ := packing b (count t) (scoreBits t) (states b)
  have fixed : ∀ xs, (pack xs).length = width t := len
  let valid := Fits (b := b) (count t) (scoreBits t) (states b)
  let unpack := Function.invFunOn pack {xs | valid xs}
  have injective : Set.InjOn pack {xs | valid xs} := fun x hx y hy => inj x y hx hy
  have decode : ∀ xs, valid xs → unpack (pack xs) = xs :=
    fun _ h => injective.leftInvOn_invFunOn h
  have push (xs : File b) (h : check xs) : valid (collect xs) := by
    simpa only [List.drop_zero] using h.2 0
  obtain ⟨output,ready⟩ := run.interpret fixed decode push (by simp)
  have last := decode (table p) (ready _ (by simp))
  simp only [List.flatMap_nil,List.flatMap_cons,List.append_nil] at output
  obtain ⟨q,path,work⟩ := run.replay fixed
  simp only [List.flatMap_nil,List.flatMap_cons,List.append_nil,List.length_nil,
    fixed,mul_zero,add_zero] at path work
  refine ⟨Nat.add_le_add_right (Postorder.rank_log p) 1,
    fun n => Postorder.fits_iff p n, run,pack,unpack,q,fixed,decode,output,last,path,?_,rfl⟩
  rw [show (Postorder.script p).length = count t from script_length _ t] at work
  exact work

end URMForestLift.Reduction.Summary.Bits.Program.Post

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.raw_sound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.local_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.all_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.table_stack
