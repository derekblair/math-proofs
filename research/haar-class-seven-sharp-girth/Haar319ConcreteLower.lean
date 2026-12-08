import Haar319FirstRowConcrete
import Haar319GroupBridge
import Haar319Decode

namespace Haar319Matrix
open Haar319.GraphBridge

def groupLaw : PortGroup genGroup where
  mul := (·*·)
  one := 1
  inv := Inv.inv
  assoc := mul_assoc
  right_one := mul_one
  inv_left := by intro a; simp
  inv_right := by intro a; simp

def groupStep : (Bool × genGroup) → Fin 3 → (Bool × genGroup) :=
  haarStep groupLaw port

def rowEncoding (s : Bool × genGroup) : Bool × Haar319Row.Row :=
  (s.1, firstRow (asMatrix s.2))

def certStep (s : Bool × Haar319Row.Row) (p : Fin 3) : Bool × Haar319Row.Row :=
  (!s.1,Haar319Row.rowMove s.1 p.val s.2)

theorem encoding_step (s : Bool × genGroup) (j : Fin 3) :
    rowEncoding (groupStep s j) = certStep (rowEncoding s) j := by
  exact Prod.ext rfl (firstRow_concrete s.1 s.2 j).symm

theorem encoding_origin : rowEncoding (true, (1 : genGroup)) =
    (true, Array.replicate 7 0) := by
  change (true, firstRow (asMatrix (1 : genGroup))) = (true, Array.replicate 7 0)
  apply congrArg (fun a : Array Nat => (true,a))
  apply Array.ext
  · rw [Array.size_replicate, firstRow_size]
  · intro n hn1 hn2
    have h : n < 7 := by simpa only [Array.size_replicate] using hn2
    let j : Fin 7 := ⟨n,h⟩
    change (firstRow (asMatrix (1 : genGroup)))[n]'hn1 = (Array.replicate 7 0)[n]'hn2
    have ev := firstRow_entry (asMatrix (1 : genGroup)) j
    change (firstRow (asMatrix (1 : genGroup)))[n]! = (asMatrix (1 : genGroup) 0 j.succ).val at ev
    rw [getElem!_pos (firstRow (asMatrix (1 : genGroup))) n hn1] at ev
    rw [ev, Array.getElem_replicate]
    have hne : (0 : Fin 8) ≠ j.succ := by
      intro e
      have t := congrArg Fin.val e
      change 0 = n+1 at t
      omega
    change ((1 : Sq 7 F251) 0 j.succ).val = 0
    rw [Matrix.one_apply_ne hne]
    rfl

theorem endpoint_word (w : List (Fin 3)) :
    (rowEncoding (w.foldl groupStep (true,1))).2 = Haar319Row.endpoint (w.map Fin.val) := by
  have e := encode_fold groupStep certStep rowEncoding encoding_step (true,1) w
  rw [encoding_origin] at e
  have mp (s : Bool × Haar319Row.Row) (l : List (Fin 3)) :
      l.foldl certStep s =
      (l.map Fin.val).foldl (fun (t : Bool × Haar319Row.Row) c => (!t.1,Haar319Row.rowMove t.1 c t.2)) s := by
    induction l generalizing s with
    | nil => rfl
    | cons j l ih =>
      simpa only [List.foldl_cons, List.map_cons, certStep] using ih (certStep s j)
  rw [mp] at e
  exact congrArg Prod.snd e

/-- No actual generated Haar cycle of length at most 44 if the entire
untrusted owner payload passes the checker. This does not replay that payload. -/
theorem no_cycle_through_44_of_owner (shift whereAt : Nat → Nat)
    (cert : Haar319Row.check shift whereAt (List.range Haar319Row.M) = true)
    (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 44)
    (v : Fin n → Bool × genGroup) (inj : ∀ a b, v a = v b → a = b)
    (edge : ∀ i, ∃ c, groupStep (v i) c = v (nextFin (by omega) i)) : False := by
  apply no_short_bipartite_cycle groupStep (haarStep_inv groupLaw port)
    (fun s => !s.1) (fun s _ => by rcases s with ⟨b,u⟩; cases b <;> rfl) (true,1) 22 n lo hi _ _ v inj edge
  · intro s hs
    have hside : s.1 = true := by
      cases h : s.1 <;> simp_all
    refine ⟨haarShift groupLaw s.2⁻¹,haarShift_comm groupLaw port _,?_⟩
    exact Prod.ext hside (groupLaw.inv_left _)
  · intro a b al bl an bn e
    apply Haar319Row.decoded_key_injective shift whereAt cert al bl an bn
    rw [← endpoint_word a, ← endpoint_word b, e]

#print axioms no_cycle_through_44_of_owner
end Haar319Matrix
