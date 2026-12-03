module

public import K4D9P.QH

/-! K4D9P.QHSplit — assemble a Lemma QH certificate from separately checked pieces (pair scan in chunks), to keep each
kernel check small (bridge B4; Δ = 9 port of K4D10G.QHSplit for phase B1; native, Neon review pending). -/

@[expose] public section
namespace K4D9P
open K4D9C

def qhPairs (cq : List (Nat × Nat)) (pw : List (List Nat)) (Lf chunk : List Nat) : Bool :=
  chunk.all fun S => Lf.all fun T => !coverC cq S T || hasP pw S T 6

theorem all_flatten {f : Nat → Bool} : ∀ (cs : List (List Nat)), (∀ c ∈ cs, c.all f = true) → cs.flatten.all f = true
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.flatten_cons, List.all_append, Bool.and_eq_true]
    exact ⟨h c (List.mem_cons_self ..), all_flatten cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩

theorem qhCert_intro {q : Nat} {cq : List (Nat × Nat)} {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (cs : List (List Nat)) (hL : cs.flatten = Lf)
    (h1 : pw.all (pv q cq) = true) (h2 : (List.range (2 ^ q)).all (fun S => Lf.contains S || hasP pw S S 7) = true)
    (h3 : ∀ c ∈ cs, qhPairs cq pw Lf c = true) (h4 : (Lf.all fun S => decide (popc q S ≤ A)) = true) :
    qhCert q cq pw Lf A = true := by
  have h3' : (Lf.all fun S => Lf.all fun T => !coverC cq S T || hasP pw S T 6) = true := by
    rw [← hL]; exact all_flatten cs (fun c hc => by have := h3 c hc; rw [hL]; exact this)
  simp only [qhCert, h1, h2, h3', h4, Bool.and_self]

end K4D9P
end
