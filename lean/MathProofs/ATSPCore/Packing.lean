import MathProofs.ATSPCore.Peel
import MathProofs.ATSPCore.Branches

/-! Encode disjoint physical paths as one permutation of the nonsources.
The equivalence preserves the exact sum, even for negative charges. -/
noncomputable section
namespace ATSPCore.Packing
open Finset
open scoped Classical
variable {V I : Type}

inductive Read (N : Network V I) (T : Finset V) (B : Finset (V × V)) :
    List (V × V) → List V → ℤ → Prop
  | done : Read N T B [] [] 0
  | more {s x y l r c} (ok : N.direct x y) (pin : y ∈ T → Pair B s y)
      (tail : Read N T B (advance T s y l) r c) :
      Read N T B ((s,x)::l) (y::r) (N.price x y+c)

def charge (N : Network V I) (D : Finset V) (g : V → V) := ∑ x ∈ D, N.price x (g x)

variable {D Q T : Finset V} {x y : V} {l : List (V × V)}
  {g : V → V} {N : Network V I} {B : Finset (V × V)} {r : List V} {c : ℤ}

lemma order_cons : Word.Order Q (y::r) ↔ y ∈ Q ∧ Word.Order (Q.erase y) r := by
  simp only [Word.Order,List.nodup_cons,List.mem_cons,mem_erase]
  constructor
  · rintro ⟨⟨hn,nd⟩,h⟩
    refine ⟨(h _).mp (.inl rfl),nd,?_⟩
    intro v
    rw [← h]
    by_cases he : v = y
    · subst v
      simp [hn]
    simp [he]
  rintro ⟨hy,nd,h⟩
  have hn : y ∉ r := fun ht => ((h y).mp ht).1 rfl
  refine ⟨⟨hn,nd⟩,?_⟩
  intro v
  rw [h]
  by_cases he : v = y
  · subst v
    simp [hy]
  simp [he]

theorem encode (b : Board T D Q l) (a : Paths N T B D Q l g) :
    ∃ r, Word.Order Q r ∧ Read N T B l r (charge N D g) := by
  generalize he : Q.card = k
  induction k using Nat.strong_induction_on generalizing D Q l with
  | h k ih =>
    cases l with
    | nil =>
      have empty : D = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨p,hp,_⟩ := a.root _ hx
        simp at hp
      have none : Q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨u,hu,_⟩ := a.bij.onto _ hy
        simp [empty] at hu
      rw [empty,none]
      exact ⟨[],by simp [Word.Order],by simpa [charge] using (Read.done (N := N) (T := T) (B := B))⟩
    | cons p l =>
      obtain ⟨s,x⟩ := p
      have hx := b.start.1
      have hy := a.bij.into _ hx
      obtain ⟨hp,hs⟩ := peel b a
      obtain ⟨r,hr,ht⟩ := ih _ ((card_erase_lt_of_mem hy).trans_eq he) (b.shrink hy) hs rfl
      refine ⟨g x::r,order_cons.mpr ⟨hy,hr⟩,?_⟩
      unfold charge
      rw [← add_sum_erase D _ hx]
      exact .more (a.allowed _ hx) hp ht

theorem decode (read : Read N T B l r c) (b : Board T D Q l) (ord : Word.Order Q r) :
    ∃ g, Paths N T B D Q l g ∧ charge N D g = c := by
  induction read generalizing D Q with
  | done =>
    have q : Q = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := (ord.2 x).mpr hx
      simp at this
    have d : D = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := (b.heads x).mpr ⟨hx,by simp [q]⟩
      simp at this
    subst Q D
    exact ⟨id,⟨⟨by simp,by simp,by simp⟩,by simp,by simp,by simp⟩,by simp [charge]⟩
  | @more s x y l r c ok pin _ ih =>
    obtain ⟨hy,hr⟩ := order_cons.mp ord
    have hx := b.start.1
    obtain ⟨f,hf,hc⟩ := ih (b.shrink hy) hr
    obtain ⟨g,hg,eq,rest⟩ := extend hx hy hf.bij
    subst y
    refine ⟨g,restore b hg ok pin (hf.congr rest),?_⟩
    unfold charge at *
    rw [← add_sum_erase D _ hx,← hc]
    exact congrArg _ (sum_congr rfl fun u hu => by rw [rest _ hu])

def initial (l : List V) := l.map fun v => (v,v)

variable [Fintype V] {P : Parts V} {es : List V}

lemma initial_board (e : Word.Order P.exits es) :
    Board P.sinks P.rows P.letters (initial es) := by
  have eq : (initial es).map Prod.snd = es := by simp [initial,Function.comp_def]
  constructor
  · rw [eq]
    exact e.1
  · intro v
    rw [eq,e.2,mem_rows,mem_letters,Parts.exits,mem_sdiff]
    tauto
  · intro v hv
    rw [mem_rows,Parts.sinks,mem_sdiff]
    have := mem_letters.mp hv
    tauto
  intro v hv hh
  exact mem_rows.mp hv (mem_sdiff.mp hh).1

theorem paths_iff (e : Word.Order P.exits es) (proper : Proper P B) :
    Paths N P.sinks B P.rows P.letters (initial es) g ↔ Cover N P B g := by
  have mem (v : V) (hv : v ∈ P.exits) : (v,v) ∈ initial es :=
    List.mem_map.mpr ⟨v,(e.2 v).mpr hv,rfl⟩
  constructor
  · intro a
    refine ⟨a.bij,a.allowed,?_,?_⟩
    · intro x hx
      obtain ⟨p,hp,q⟩ := a.root x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      exact ⟨v,(e.2 v).mp hv,q⟩
    rintro ⟨v,y⟩ hb
    have h : v ∈ P.exits := (proper (v,y) hb).1
    obtain ⟨hu,hr⟩ := mem_sdiff.mp h
    obtain ⟨t,hq,ht,p⟩ := finish a.bij (mem_rows.mpr hr) (fun hh => mem_letters.mp hh hu)
    have sink := ((initial_board e).sinks _ hq).mp ht
    have eq : t = y := a.pair (v,v) (mem v h) t sink p y hb
    exact eq ▸ p
  intro a
  refine ⟨a.bij,a.direct,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,p⟩ := a.rooted u hu
    exact ⟨(v,v),mem v hv,p⟩
  intro q hq t ht p y hb
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
  have hy := (proper _ hb).2
  exact p.unique (a.pins (v,y) hb) (fun h => mem_rows.mp h (mem_sdiff.mp ht).1)
    (fun h => mem_rows.mp h (mem_sdiff.mp hy).1)

theorem packed_iff (e : Word.Order P.exits es) (proper : Proper P B) (d : ℤ) :
    Routed N P B d ↔ ∃ r c, Word.Order P.letters r ∧ Read N P.sinks B (initial es) r c ∧ c ≤ d := by
  constructor
  · rintro ⟨g,a,h⟩
    obtain ⟨r,hr,q⟩ := encode (initial_board e) ((paths_iff e proper).mpr a)
    exact ⟨r,_,hr,q,h⟩
  rintro ⟨r,c,hr,q,h⟩
  obtain ⟨g,a,eq⟩ := decode q (initial_board e) hr
  exact ⟨g,(paths_iff e proper).mp a,eq.trans_le h⟩

end ATSPCore.Packing
