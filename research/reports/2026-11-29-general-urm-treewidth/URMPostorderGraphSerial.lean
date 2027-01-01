import URMPostorderGraphTape

/-!
Produce the reverse script from a preorder file of the numbered
tree. The file starts with the unary slot count. Every node carries
the command word that the postorder script emits for it, low bit
first, then a terminator. A pending-command stack turns preorder
into reverse postorder. A join parks a three-symbol mark, a unary
command parks its frame and a leaf goes straight to the output.
When a subtree completes, parked entries move to the output until
a join still waiting for its left child is found. The decoder and
the frame list are semantic views, not transitions.
-/
namespace URMBitRun.Graph.Serial
open Trial Script Lookup URMBitRun.Graph.Tape URMSeparator.Slots
variable {p w t : Nat}

abbrev Tape := Lookup.Tape

/-- One preorder node: its command word in file order, then a terminator. -/
def node (w t : Nat) (c : Cmd t) : Tape := (write w c).map some ++ [none]

/-- Preorder file of the commands, without the header. -/
def body : Code p w t → Tape
  | .leaf => node w t .leaf
  | .add _ i d => node w t (.one (.add i)) ++ body d
  | .drop _ i d => node w t (.one (.drop i)) ++ body d
  | .edge e i j d => node w t (edge i j e) ++ body d
  | .join l r => node w t .join ++ (body l ++ body r)

/-- The unary slot count precedes the nodes. -/
def preorder (d : Code p w t) : Tape := (Packet.unary (t+1)).map some ++ body d

inductive Mode where
  | head | read | tagged | tag | copy | join | leaf | close | mark | emit | over
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  input : Tape
  park : Tape
  out : Tape
  slots : Nat
  deriving DecidableEq, Repr

def start (d : Code p w t) : State := ⟨.head,preorder d,[],[],0⟩
def finish (d : Code p w t) : State := ⟨.over,[],[],(URMBitRun.Graph.Tape.file d).reverse,t+1⟩

/-- Reading a node pushes the bottom terminator of its park entry
before the second bit decides between leaf, join and unary command.
The top terminator of a join mark identifies it during the cascade. -/
def step (s : State) : Option State :=
  match s.pc with
  | .head => match s.input with
    | some true::xs => some {s with input := xs, slots := s.slots+1}
    | some false::xs => some {s with pc := .read, input := xs}
    | _ => none
  | .read => match s.input with
    | some true::xs => some {s with pc := .tagged, input := xs, park := none::s.park}
    | some false::xs => some {s with pc := .tag, input := xs, park := none::s.park}
    | _ => none
  | .tagged => some {s with pc := .copy, park := some true::s.park}
  | .tag => match s.input with
    | some false::xs => some {s with pc := .leaf, input := xs, out := some false::s.out}
    | some true::xs => some {s with pc := .join, input := xs, park := some false::s.park}
    | _ => none
  | .copy => match s.input with
    | some b::xs => some {s with input := xs, park := some b::s.park}
    | none::xs => some {s with pc := .read, input := xs}
    | _ => none
  | .join => match s.input with
    | none::xs => some {s with pc := .read, input := xs, park := none::s.park}
    | _ => none
  | .leaf => match s.input with
    | none::xs => some {s with pc := .close, input := xs, out := some false::s.out}
    | _ => none
  | .close => match s.park with
    | none::ys => some {s with pc := .mark, park := ys, out := none::s.out}
    | _ => none
  | .mark => match s.park with
    | [] => some {s with pc := .over}
    | none::ys => some {s with pc := .read, park := some true::ys}
    | some _::_ => some {s with pc := .emit}
  | .emit => match s.park with
    | z::ys => some {s with park := ys, out := z::s.out, pc := if z.isNone then .mark else .emit}
    | _ => none
  | .over => none

/-- Every symbol is two bits. Eleven modes fit in four. -/
def cells (s : State) :=
  2*(s.input.length+s.park.length+s.out.length)+s.slots+4

/-- A unary word in progress owns one park symbol more than it has
paid for. Reserve it in every mode except the pure copy and the halt. -/
def charge (s : State) := cells s +
  (match s.pc with | .copy | .over => 0 | _ => 2)

theorem conserve (s t : State) (e : step s = some t) : charge t ≤ charge s := by
  obtain ⟨pc,input,park,out,slots⟩ := s
  simp only [step] at e
  split at e <;> repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    subst_vars
    simp only [charge,cells, *,List.length_cons,List.length_nil]
    omega

theorem peak {d : Code p w t} {n : Nat} {s : State} (r : Run step (start d) n s) :
    cells s ≤ 2*(preorder d).length + 6 := by
  have le := r.conserve charge conserve
  have ge : cells s ≤ charge s := by unfold charge; omega
  simp only [charge,cells,start,List.length_nil] at le ⊢
  omega

theorem retime {n k : Nat} {s u : State} (h : Run step s n u) (e : n = k) :
    Run step s k u := e ▸ h

/-- The commands already on the output tape, in emission order. -/
def done (w : Nat) (cs : List (Cmd t)) : Tape := (encode (cs.map (write w))).reverse

theorem done_cons (cs : List (Cmd t)) (c : Cmd t) :
    done w (cs ++ [c]) = (frame (write w c)).reverse ++ done w cs := by
  simp only [done,List.map_append,encode,List.flatMap_append,List.map_singleton,
    List.flatMap_singleton,frame,List.reverse_append,List.reverse_singleton,
    List.map_reverse,List.reverse_reverse,List.singleton_append]

theorem done_nil : done w ([] : List (Cmd t)) = [] := rfl

theorem frame_leaf : (frame (write w (.leaf : Cmd t))).reverse = [none, some false, some false] := rfl
theorem frame_join : frame (write w (.join : Cmd t)) = [some true, some false, none] := rfl

theorem emit_append (d : Code p w t) (xs ys : List (Cmd t)) :
    emit d (xs ++ ys) = emit d xs ++ ys := by
  induction d generalizing xs ys with
  | leaf => rfl
  | add x i d ih => rw [emit,emit,← List.cons_append,ih]
  | drop x i d ih => rw [emit,emit,← List.cons_append,ih]
  | edge e i j d ih => rw [emit,emit,← List.cons_append,ih]
  | join l r il ir => rw [emit,emit,← List.cons_append,ir,il]

theorem emit_add (x : Nat) (i : Fin (t+1)) (d : Code p w t) :
    emit (.add x i d) [] = emit d [] ++ [.one (.add i)] := by
  rw [emit]
  exact emit_append d [] [.one (.add i)]

theorem emit_drop (x : Nat) (i : Fin (t+1)) (d : Code p w t) :
    emit (.drop x i d) [] = emit d [] ++ [.one (.drop i)] := by
  rw [emit]
  exact emit_append d [] [.one (.drop i)]

theorem emit_edge (e : Row p w) (i j : Fin (t+1)) (d : Code p w t) :
    emit (.edge e i j d) [] = emit d [] ++ [edge i j e] := by
  rw [emit]
  exact emit_append d [] [edge i j e]

theorem emit_join (l r : Code p w t) :
    emit (.join l r) [] = emit l [] ++ emit r [] ++ [.join] := by
  rw [emit]
  have h1 : emit r [.join] = emit r [] ++ [.join] := emit_append r [] [.join]
  have h2 : emit l (emit r [] ++ [.join]) = emit l (emit r []) ++ [.join] :=
    emit_append l (emit r []) [.join]
  have h3 : emit l (emit r []) = emit l [] ++ emit r [] := emit_append l [] (emit r [])
  rw [h1,h2,h3]

/-- Pending park entries. The mark of a join is the leaf frame while
its left child is read and the join frame while its right child is. -/
inductive Frame (t : Nat) where
  | left | right | cmd (c : Cmd t)

def pack (w : Nat) : List (Frame t) → Tape
  | [] => []
  | .left :: fs => [none, some false, none] ++ pack w fs
  | .right :: fs => [some true, some false, none] ++ pack w fs
  | .cmd c :: fs => frame (write w c) ++ pack w fs

theorem pack_nil : pack w ([] : List (Frame t)) = [] := rfl
theorem pack_left (fs : List (Frame t)) :
    pack w (.left :: fs) = [none, some false, none] ++ pack w fs := rfl
theorem pack_right (fs : List (Frame t)) :
    pack w (.right :: fs) = [some true, some false, none] ++ pack w fs := rfl
theorem pack_cmd (c : Cmd t) (fs : List (Frame t)) :
    pack w (.cmd c :: fs) = frame (write w c) ++ pack w fs := rfl

/-- Steps from the first node bit to the moment the subtree's last
command has joined the continuation. -/
def cost : Code p w t → Nat
  | .leaf => 4
  | .add _ i d => cost d + 2*(write w (.one (.add i))).length + 4
  | .drop _ i d => cost d + 2*(write w (.one (.drop i))).length + 4
  | .edge e i j d => cost d + 2*(write w (edge i j e)).length + 4
  | .join l r => cost l + cost r + 8

/-- The header, the tree and the final empty mark. -/
def time (d : Code p w t) := (t+1) + 1 + (cost d + 1)

theorem unary_succ (n : Nat) : Packet.unary (n+1) = true :: Packet.unary n := by
  rw [Packet.unary,Packet.unary,List.replicate_succ,List.cons_append]

theorem word_ne_nil (c : Cmd t) : write w c ≠ [] := by
  cases c with
  | one u => cases u <;> simp [write,slot]
  | _ => simp [write]

theorem frame_head {xs : Word} (h : xs ≠ []) : ∃ b zs, frame xs = some b :: zs := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    have form : frame (a :: xs) = xs.reverse.map some ++ (some a :: [none]) := by
      rw [frame,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
        List.singleton_append]
    rw [form]
    have all (z : Option Bool) (hz : z ∈ xs.reverse.map some) : ∃ b, z = some b := by
      obtain ⟨y,_,hy⟩ := List.mem_map.mp hz
      exact ⟨y,hy.symm⟩
    match hx : xs.reverse.map some with
    | [] => exact ⟨a,[none],rfl⟩
    | z::zs =>
      obtain ⟨b,hb⟩ := all z (by rw [hx]; exact List.mem_cons_self)
      exact ⟨b,zs ++ some a :: [none],by rw [hb,List.cons_append]⟩

private theorem copy (xs : Word) (rest park out : Tape) (slots : Nat) :
    Run step ⟨.copy,xs.map some ++ none::rest,park,out,slots⟩ (xs.length+1)
      ⟨.read,rest,xs.reverse.map some ++ park,out,slots⟩ := by
  induction xs generalizing park with
  | nil => exact .one rfl
  | cons b xs ih =>
    rw [List.map_cons,List.cons_append,List.length_cons,List.reverse_cons,List.map_append,
      List.map_singleton,List.append_assoc,List.singleton_append,
      show xs.length+1+1 = (xs.length+1)+1 by omega]
    exact .next rfl (ih (some b::park))

private theorem header (n : Nat) (rest park out : Tape) (k : Nat) :
    Run step ⟨.head,(Packet.unary n).map some ++ rest,park,out,k⟩ (n+1)
      ⟨.read,rest,park,out,k+n⟩ := by
  induction n generalizing k with
  | zero => exact .one rfl
  | succ n ih =>
    rw [unary_succ,List.map_cons,show k+(n+1) = (k+1)+n by omega]
    exact .next rfl (ih (k+1))

private theorem drain (xs : Word) (rest park out : Tape) (slots : Nat) :
    Run step ⟨.emit,rest,xs.map some ++ none::park,out,slots⟩ (xs.length+1)
      ⟨.mark,rest,park,none::xs.reverse.map some ++ out,slots⟩ := by
  induction xs generalizing out with
  | nil => exact .one rfl
  | cons b xs ih =>
    rw [List.map_cons,List.cons_append,List.length_cons,List.reverse_cons,List.map_append,
      List.map_singleton,List.cons_append,List.append_assoc,List.singleton_append,
      show xs.length+1+1 = (xs.length+1)+1 by omega]
    exact .next rfl (ih (some b::out))

/-- Move one frame from the park to the output. -/
private theorem frame_emit (xs : Word) (rest park out : Tape) (slots : Nat) :
    Run step ⟨.emit,rest,frame xs ++ park,out,slots⟩ (xs.length+1)
      ⟨.mark,rest,park,(frame xs).reverse ++ out,slots⟩ := by
  have form : frame xs = xs.reverse.map some ++ [none] := rfl
  rw [form,List.append_assoc,List.singleton_append,List.reverse_append,List.reverse_singleton,
    List.singleton_append,← List.map_reverse,List.reverse_reverse]
  have r := drain xs.reverse rest park out slots
  rw [List.length_reverse,List.reverse_reverse] at r
  exact r

/-- Move one parked command frame to the output. -/
theorem frame_run (c : Cmd t) (rest park : Tape) (cs : List (Cmd t)) (slots : Nat) :
    Run step ⟨.mark,rest,frame (write w c) ++ park,done w cs,slots⟩ ((write w c).length+2)
      ⟨.mark,rest,park,done w (cs ++ [c]),slots⟩ := by
  obtain ⟨b,zs,head⟩ := frame_head (word_ne_nil c)
  have first : Run step ⟨.mark,rest,frame (write w c) ++ park,done w cs,slots⟩ 1
      ⟨.emit,rest,frame (write w c) ++ park,done w cs,slots⟩ := by
    rw [head,List.cons_append]
    exact .one rfl
  have body := frame_emit (write w c) rest park (done w cs) slots
  rw [← done_cons] at body
  exact retime (first.append body) (by omega)

/-- Read a unary node whose word starts with a one bit. -/
private theorem park_unary (c : Cmd t) (bs : Word) (form : write w c = true :: bs)
    (rest park out : Tape) (slots : Nat) :
    Run step ⟨.read,node w t c ++ rest,park,out,slots⟩ ((write w c).length+2)
      ⟨.read,rest,frame (write w c) ++ park,out,slots⟩ := by
  have input_eq : node w t c ++ rest = some true :: (List.map some bs ++ none::rest) := by
    rw [node,form,List.map_cons,List.cons_append,List.cons_append,List.append_assoc,
      List.singleton_append]
  have park_eq : frame (write w c) ++ park =
      List.map some (List.reverse bs) ++ (some true :: none :: park) := by
    rw [frame,form,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.append_assoc,List.singleton_append,List.singleton_append]
  rw [input_eq,park_eq,form,List.length_cons,
    show bs.length+1+2 = ((bs.length+1)+1)+1 by omega]
  exact .next rfl (.next rfl (copy bs rest (some true::none::park) out slots))

private theorem macro_unary (c : Cmd t) (bs : Word) (form : write w c = true :: bs)
    (d : Code p w t)
    (ih : ∀ (rest : Tape) (fs : List (Frame t)) (cs : List (Cmd t)) (slots : Nat) (Q : State) (m : Nat),
      Run step ⟨.mark,rest,pack w fs,done w (cs ++ emit d []),slots⟩ m Q →
      Run step ⟨.read,body d ++ rest,pack w fs,done w cs,slots⟩ (cost d + m) Q)
    (rest : Tape) (fs : List (Frame t)) (cs : List (Cmd t)) (slots : Nat) (Q : State) (m : Nat)
    (h : Run step ⟨.mark,rest,pack w fs,done w (cs ++ emit d [] ++ [c]),slots⟩ m Q) :
    Run step ⟨.read,node w t c ++ (body d ++ rest),pack w fs,done w cs,slots⟩
      (cost d + 2*(write w c).length + 4 + m) Q := by
  have next : Run step ⟨.mark,rest,pack w (.cmd c :: fs),done w (cs ++ emit d []),slots⟩
      ((write w c).length+2 + m) Q := by
    rw [pack_cmd]
    exact (frame_run c rest (pack w fs) (cs ++ emit d []) slots).append h
  have parked := park_unary c bs form (body d ++ rest) (pack w fs) (done w cs) slots
  rw [← pack_cmd] at parked
  exact retime (parked.append (ih rest (.cmd c :: fs) cs slots Q _ next)) (by omega)

/-- Reading one tree ends where its emitted commands meet the
continuation parked below. The step count is exact. -/
theorem read_tree (d : Code p w t) : ∀ (rest : Tape) (fs : List (Frame t)) (cs : List (Cmd t))
    (slots : Nat) (Q : State) (m : Nat),
    Run step ⟨.mark,rest,pack w fs,done w (cs ++ emit d []),slots⟩ m Q →
    Run step ⟨.read,body d ++ rest,pack w fs,done w cs,slots⟩ (cost d + m) Q := by
  induction d with
  | leaf =>
    intro rest fs cs slots Q m h
    rw [emit,done_cons,frame_leaf] at h
    have hc : cost ((.leaf : Code p w t)) = 4 := rfl
    rw [body,node,write,List.map_cons,List.map_cons,List.map_nil,List.cons_append,
      List.cons_append,List.cons_append]
    exact retime (.next rfl (.next rfl (.next rfl (.next rfl h)))) (by omega)
  | add x i d ih =>
    intro rest fs cs slots Q m h
    rw [emit_add,← List.append_assoc] at h
    rw [body,List.append_assoc]
    exact macro_unary _ _ rfl d ih rest fs cs slots Q m h
  | drop x i d ih =>
    intro rest fs cs slots Q m h
    rw [emit_drop,← List.append_assoc] at h
    rw [body,List.append_assoc]
    exact macro_unary _ _ rfl d ih rest fs cs slots Q m h
  | edge e i j d ih =>
    intro rest fs cs slots Q m h
    rw [emit_edge,← List.append_assoc] at h
    rw [body,List.append_assoc]
    exact macro_unary _ _ rfl d ih rest fs cs slots Q m h
  | join l r il ir =>
    intro rest fs cs slots Q m h
    have hc : cost (.join l r) = cost l + cost r + 8 := rfl
    have right : Run step ⟨.mark,rest,pack w (.right :: fs),
        done w ((cs ++ emit l []) ++ emit r []),slots⟩ (2+2+m) Q := by
      rw [pack_right]
      have fr := frame_run (w := w) (.join : Cmd t) rest (pack w fs)
        ((cs ++ emit l []) ++ emit r []) slots
      rw [frame_join] at fr
      have hl : (write w (.join : Cmd t)).length = 2 := rfl
      exact retime (fr.append (by rw [emit_join,← List.append_assoc,← List.append_assoc] at h; exact h))
        (by omega)
    have inner : Run step ⟨.mark,body r ++ rest,pack w (.left :: fs),done w (cs ++ emit l []),slots⟩
        ((cost r + (2+2+m)) + 1) Q :=
      .next rfl (ir rest (.right :: fs) (cs ++ emit l []) slots Q _ right)
    have left : Run step ⟨.read,body l ++ (body r ++ rest),pack w (.left :: fs),done w cs,slots⟩
        (cost l + ((cost r + (2+2+m)) + 1)) Q :=
      il (body r ++ rest) (.left :: fs) cs slots Q _ inner
    have preorder_eq : body (.join l r) ++ rest =
        [some false, some true, none] ++ (body l ++ (body r ++ rest)) := by
      rw [body,node,write,List.map_cons,List.map_cons,List.map_nil,List.append_assoc,
        List.append_assoc,List.append_assoc,List.singleton_append]
      rfl
    rw [preorder_eq]
    have s1 : step ⟨.read,[some false,some true,none] ++ (body l ++ (body r ++ rest)),
        pack w fs,done w cs,slots⟩ = some ⟨.tag,[some true,none] ++ (body l ++ (body r ++ rest)),
        none :: pack w fs,done w cs,slots⟩ := rfl
    have s2 : step ⟨.tag,[some true,none] ++ (body l ++ (body r ++ rest)),
        none :: pack w fs,done w cs,slots⟩ = some ⟨.join,[none] ++ (body l ++ (body r ++ rest)),
        some false :: none :: pack w fs,done w cs,slots⟩ := rfl
    have s3 : step ⟨.join,[none] ++ (body l ++ (body r ++ rest)),
        some false :: none :: pack w fs,done w cs,slots⟩ = some ⟨.read,body l ++ (body r ++ rest),
        pack w (Frame.left :: fs),done w cs,slots⟩ := by rw [pack_left]; rfl
    exact retime (.next s1 (.next s2 (.next s3 left))) (by omega)

theorem produce (d : Code p w t) : Run step (start d) (time d) (finish d) := by
  have last : Run step ⟨.mark,[],[],done w (emit d []),t+1⟩ 1 ⟨.over,[],[],done w (emit d []),t+1⟩ :=
    .one rfl
  have tree := read_tree d [] [] [] (t+1) ⟨.over,[],[],done w (emit d []),t+1⟩ 1 last
  rw [pack_nil,done_nil,List.append_nil] at tree
  have top := header (t+1) (body d) [] [] 0
  rw [Nat.zero_add] at top
  have all := top.append tree
  exact retime all (by unfold time; omega)

theorem bounded {x y : State} {n : Nat} (r : Run step x n y) (le : charge x ≤ K) :
    Span step charge K x n y := by
  induction r with
  | nil => exact .stop le
  | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve _ _ e) le))

theorem span (d : Code p w t) :
    Span step charge (2*(preorder d).length+6) (start d) (time d) (finish d) := by
  have cap : charge (start d) ≤ 2*(preorder d).length+6 := by
    simp only [charge,cells,start,List.length_nil]
    omega
  exact bounded (produce d) cap

theorem halt (d : Code p w t) : step (finish d) = none := rfl

theorem encode_cons (x : Word) (xs : List Word) : encode (x::xs) = frame x ++ encode xs := rfl

theorem frame_length (x : Word) : (frame x).length = x.length+1 := by simp [frame]

theorem encode_length (xs : List Word) :
    (encode xs).length = (xs.map fun x => x.length+1).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [encode_cons,List.length_append,frame_length,List.map_cons,List.sum_cons,ih]

theorem node_length (c : Cmd t) : (node w t c).length = (write w c).length+1 := by
  simp [node]

theorem body_sum (d : Code p w t) :
    (body d).length = ((emit d []).map fun c => (node w t c).length).sum := by
  induction d with
  | leaf => rfl
  | add x i d ih =>
    rw [body,emit_add,List.length_append,ih,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    omega
  | drop x i d ih =>
    rw [body,emit_drop,List.length_append,ih,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    omega
  | edge e i j d ih =>
    rw [body,emit_edge,List.length_append,ih,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    omega
  | join l r il ir =>
    rw [body,emit_join,List.length_append,List.length_append,il,ir,List.map_append,
      List.map_append,List.sum_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil]
    omega

theorem encoded_nodes (cs : List (Cmd t)) :
    (encode (cs.map (write w))).length = (cs.map fun c => (node w t c).length).sum := by
  simp only [encode_length,List.map_map,Function.comp_def,node_length]

/-- The preorder file has exactly one header and one node per script frame. -/
theorem body_length (d : Code p w t) :
    (body d).length = (URMBitRun.Graph.Tape.file d).length := by
  rw [body_sum,Tape.file,encoded_nodes]

theorem preorder_length (d : Code p w t) :
    (preorder d).length = (t+2) + (URMBitRun.Graph.Tape.file d).length := by
  rw [preorder,List.length_append,List.length_map,Packet.unary,List.length_append,
    List.length_replicate,List.length_singleton,body_length]

private theorem node_bound (w t : Nat) (c : Cmd t) : (node w t c).length ≤ 2*(t+1)+w+6 := by
  cases c with
  | one u =>
    cases u <;> simp [node,write,slot,Packet.unary,length_word] <;> omega
  | _ => simp [node,write] <;> omega

theorem body_bound (d : Code p w t) : (body d).length ≤ d.nodes * (2*(t+1)+w+6) := by
  induction d with
  | leaf => rw [body,Tree.nodes,Nat.one_mul]; exact node_bound w t (.leaf : Cmd t)
  | add x i d ih =>
    rw [body,Tree.nodes,List.length_append,Nat.succ_mul]
    have := node_bound w t (.one (.add i) : Cmd t)
    omega
  | drop x i d ih =>
    rw [body,Tree.nodes,List.length_append,Nat.succ_mul]
    have := node_bound w t (.one (.drop i) : Cmd t)
    omega
  | edge e i j d ih =>
    rw [body,Tree.nodes,List.length_append,Nat.succ_mul]
    have := node_bound w t (edge i j e)
    omega
  | join l r il ir =>
    rw [body,Tree.nodes,List.length_append,List.length_append,Nat.add_mul,Nat.add_mul]
    have := node_bound w t (.join : Cmd t)
    omega

theorem preorder_bound (d : Code p w t) :
    (preorder d).length ≤ (t+2) + d.nodes * (2*(t+1)+w+6) := by
  rw [preorder,List.length_append,List.length_map,Packet.unary,List.length_append,
    List.length_replicate,List.length_singleton]
  have := body_bound d
  omega

private theorem unary_cost (c : Cmd t) (d : Code p w t) (le : cost d ≤ 6*(body d).length) :
    cost d + 2*(write w c).length + 4 ≤ 6*(node w t c ++ body d).length := by
  simp only [node,List.length_append,List.length_map,List.length_singleton]
  omega

theorem cost_bound (d : Code p w t) : cost d ≤ 6*(body d).length := by
  induction d with
  | leaf => simp [body,cost,node,write]
  | add x i d ih => exact unary_cost _ d ih
  | drop x i d ih => exact unary_cost _ d ih
  | edge e i j d ih => exact unary_cost _ d ih
  | join l r il ir =>
    simp only [cost,body,node,write,List.length_append,List.length_map,
      List.length_cons,List.length_nil,Nat.mul_add]
    omega

/-- A bound from the slot count, the weight width and the node count. -/
def envelope (t w D : Nat) := (t+2) + 6*((t+2) + D * (2*(t+1)+w+6))

theorem time_bound (d : Code p w t) : time d ≤ envelope t w d.nodes := by
  have c := cost_bound d
  have b := body_bound d
  unfold time envelope
  omega

end URMBitRun.Graph.Serial

#print axioms URMBitRun.Graph.Serial.step
#print axioms URMBitRun.Graph.Serial.conserve
#print axioms URMBitRun.Graph.Serial.peak
#print axioms URMBitRun.Graph.Serial.emit_append
#print axioms URMBitRun.Graph.Serial.frame_run
#print axioms URMBitRun.Graph.Serial.read_tree
#print axioms URMBitRun.Graph.Serial.produce
#print axioms URMBitRun.Graph.Serial.span
#print axioms URMBitRun.Graph.Serial.body_bound
#print axioms URMBitRun.Graph.Serial.cost_bound
#print axioms URMBitRun.Graph.Serial.time_bound
#print axioms URMBitRun.Graph.Serial.frame_head
#print axioms URMBitRun.Graph.Serial.done_cons
#print axioms URMBitRun.Graph.Serial.emit_add
#print axioms URMBitRun.Graph.Serial.emit_join
#print axioms URMBitRun.Graph.Serial.preorder_bound
#print axioms URMBitRun.Graph.Serial.body_length
#print axioms URMBitRun.Graph.Serial.preorder_length
