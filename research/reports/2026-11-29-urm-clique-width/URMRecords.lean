import URMEvaluator

namespace URMPortEncoding.Machine
variable {V L : Type*} [DecidableEq V] [DecidableEq L] {p q : V → V}

def stream (p : V → V) : Term V L → List (Finset (L × L))
  | .vertex _ _ => []
  | .rename t _ | .join t _ => stream p t
  | .union l r => stream p l ++ (stream p r ++ [crossing p l r])

theorem stream_length (p q : V → V) (t : Term V L) :
    (stream p t).length = (stream q t).length := by
  induction t <;> simp_all [stream]

theorem evaluate_safe (ip : Function.Involutive p) (t : Term V L)
    (ok : t.Valid) (w : Finset L) (out : evaluate p t = some w) : Safe p t := by
  induction t generalizing w with
  | vertex => trivial
  | join t R ih => exact ih ok w (by simpa only [evaluate] using out)
  | rename t f ih =>
    have root := evaluate_sound p ip _ ok w out
    rw [evaluate, Option.bind_eq_some_iff] at out
    obtain ⟨s,hs,_⟩ := out
    exact ⟨ih ok s hs,w,root⟩
  | union l r il ir =>
    have root := evaluate_sound p ip _ ok w out
    rw [Term.Valid] at ok
    rw [evaluate, Option.bind_eq_some_iff] at out
    obtain ⟨s,hs,e⟩ := out
    rw [Option.bind_eq_some_iff] at e
    obtain ⟨u,hu,_⟩ := e
    exact ⟨il ok.2.1 s hs,ir ok.2.2 u hu,w,root⟩

theorem tracked (ip : Function.Involutive p) (t : Term V L) (ok : t.Valid)
    (safe : Safe p t) : Trackable p t := by
  obtain ⟨w,out⟩ := evaluate_complete p ip t ok safe
  exact ⟨w,evaluate_sound p ip t ok w out⟩

private theorem recover_pair (ip : Function.Involutive p) (iq : Function.Involutive q)
    {l r : Term V L} (ok : (l.union r).Valid) (sl : Safe q l) (sr : Safe q r)
    (ha : Agree p q l.support) (hb : Agree p q r.support)
    (eq : crossing p l r = crossing q l r)
    {x y} (hx : x ∈ l.support) (hy : y ∈ r.support) (h : p x = y) : q x = y := by
  let a := (l.union r).label
  have e := (crossing_spec p l r ok (a x) (a y)).mpr ⟨x,hx,y,hy,h,rfl,rfl⟩
  rw [eq] at e
  obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := (crossing_spec q l r ok _ _).mp e
  rw [Term.Valid] at ok
  obtain ⟨_,tl⟩ := tracked iq l ok.2.1 sl
  obtain ⟨_,tr⟩ := tracked iq r ok.2.2 sr
  have left := transport (b := a) tl fun z hz => by simp [a,Term.label,hz]
  have right := transport (b := a) tr fun z hz => by
    simp [a,Term.label,Set.disjoint_right.mp ok.1 hz]
  have ux : u = x := left.1
    ⟨hu, by rw [huv]; exact Set.disjoint_right.mp ok.1 hv⟩
    (stillOpen ha hx (by rw [h]; exact Set.disjoint_right.mp ok.1 hy)) eu
  have vy : v = y := right.1
    ⟨hv, by rw [← huv, iq]; exact Set.disjoint_left.mp ok.1 hu⟩
    (stillOpen hb hy (by rw [← h, ip]; exact Set.disjoint_left.mp ok.1 hx)) ev
  exact ux ▸ vy ▸ huv

theorem stream_agree (ip : Function.Involutive p) (iq : Function.Involutive q)
    (fixed : ∀ x, p x = x ↔ q x = x) (t : Term V L) (ok : t.Valid)
    (sp : Safe p t) (sq : Safe q t) (eq : stream p t = stream q t) :
    Agree p q t.support := by
  induction t with
  | vertex z i =>
    intro x hx y hy
    rw [(show y = z from hy).trans (show x = z from hx).symm]
    exact fixed x
  | join t R ih => exact ih ok sp sq eq
  | rename t f ih => exact ih ok sp.1 sq.1 eq
  | union l r il ir =>
    rw [stream,stream] at eq
    have el := List.append_inj_left eq (stream_length p q l)
    have rest := List.append_inj_right eq (stream_length p q l)
    have er := List.append_inj_left rest (stream_length p q r)
    have ec : crossing p l r = crossing q l r := by
      simpa using List.append_inj_right rest (stream_length p q r)
    have valid := ok
    rw [Term.Valid] at valid
    rw [Safe] at sp sq
    have ha := il valid.2.1 sp.1 sq.1 el
    have hb := ir valid.2.2 sp.2.1 sq.2.1 er
    have cross : ∀ x ∈ l.support, ∀ y ∈ r.support, p x = y ↔ q x = y := by
      intro x hx y hy
      exact ⟨recover_pair ip iq ok sq.1 sq.2.1 ha hb ec hx hy,
        recover_pair iq ip ok sp.1 sp.2.1 (fun u i v j => (ha u i v j).symm)
          (fun u i v j => (hb u i v j).symm) ec.symm hx hy⟩
    intro x hx y hy
    rw [Term.support] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ha x hx y hy
    · exact cross x hx y hy
    · have flip : ∀ f : V → V, Function.Involutive f → (f x = y ↔ f y = x) := by
        intro f hi
        constructor <;> intro e <;> rw [← e, hi]
      exact (flip p ip).trans ((cross y hy x hx).trans (flip q iq).symm)
    · exact hb x hx y hy

variable [Fintype V]

def candidates (t : Term V L) (active : Finset V) (rs : List (Finset (L × L))) :
    Finset (V → V) :=
  Finset.univ.filter fun p => (∀ x, p (p x) = x) ∧
    (∀ x, p x = x ↔ x ∉ active) ∧ evaluate p t = some ∅ ∧ stream p t = rs

theorem reconstruct (t : Term V L) (ok : t.Valid) (all : t.support = Set.univ)
    (active : Finset V) (ip : Function.Involutive p)
    (cover : ∀ x, p x = x ↔ x ∉ active) (out : evaluate p t = some ∅) :
    candidates t active (stream p t) = {p} := by
  ext q
  simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨iq,cq,oq,eq⟩
    have agree := stream_agree ip iq (fun x => (cover x).trans (cq x).symm) t ok
      (evaluate_safe ip t ok _ out) (evaluate_safe iq t ok _ oq) eq.symm
    rw [all] at agree
    exact funext fun x => (agree x trivial (p x) trivial).mp rfl
  · rintro rfl
    exact ⟨ip,cover,out,rfl⟩

end URMPortEncoding.Machine
