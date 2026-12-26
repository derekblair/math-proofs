import MathProofs.DyadicRank.PrimeOverlay

/-! A reverse controller with no prime array input. After the writer
has finished, the cursor, payload and current workspace suffice. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B t i L : ℕ}

def firstPrime (b i : ℕ) (p : Payload W k) :=
  upper (room b k (i+1)) p % 2^(2*b)

/-- At cursor i+1 extract a certified prime and overwrite its slot
with the additional b bits of each register. -/
def move (b B L : ℕ) (ask : Query W) (i : ℕ) (p : Payload W k)
    (hp : (firstPrime b i p).Prime) : Payload W k :=
  let d := room b k (i+1)
  let s := readLive d (narrow L (i+1)) p
  let q : Entry := ⟨firstPrime b i p,hp⟩
  store (room b k i) (upper d p / 2^(2*b)) (updateLive b B ask q (narrow L i) s)

/-- Certificates live in Prop. The controller never tests primality.
The universal quantifier lets the recursive call use the proof at
the current cell without selecting a witness in Type. -/
def Safe (b B L : ℕ) (ask : Query W) : ℕ → Payload W k → Prop
  | 0, _ => True
  | i+1, p => (firstPrime b i p).Prime ∧
      ∀ hp : (firstPrime b i p).Prime, Safe b B L ask i (move b B L ask i p hp)

def resume (b B L : ℕ) (ask : Query W) :
    (i : ℕ) → (p : Payload W k) → Safe b B L ask i p → Live W L k
  | 0, p, _ => readLive (room b k 0) (narrow L 0) p
  | i+1, p, h => resume b B L ask i (move b B L ask i p h.1) (h.2 h.1)

/-- Keep the certificate and the equality together under substitution. -/
def Returns (b B L : ℕ) (ask : Query W) (i : ℕ) (p : Payload W k) (z : Live W L k) : Prop :=
  ∃ h : Safe b B L ask i p, resume b B L ask i p h = z

theorem Returns.step {ask : Query W} {p : Payload W k} {z : Live W L k}
    (hp : (firstPrime b i p).Prime)
    (hr : Returns b B L ask i (move b B L ask i p hp) z) :
    Returns b B L ask (i+1) p z := by
  obtain ⟨hs,he⟩ := hr
  exact ⟨⟨hp,fun _ => hs⟩,he⟩

def seed (b k t : ℕ) (w : W) (qs : List ℕ) :=
  store (room b k t) (load b k qs).val (startLive k (narrow (cursorWidth t) t) w)

variable {f : WorkingOracle W} {w : W} {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

/-- A proof-side description at a cut. No step computes a prefix
of the screened list or calls the reference drain. -/
def imageAt (b k B t : ℕ) (f : WorkingOracle W) (w : W) (qs : List ℕ)
    (h : ∀ q ∈ qs, q.Prime) (i : ℕ) : Payload W k :=
  store (room b k i) (stack b qs i) (liveAt b k B t f w qs h i)

structure Layout (b k B t : ℕ) (f : WorkingOracle W) (w : W) (qs : List ℕ)
    (h : ∀ q ∈ qs, q.Prime) : Prop where
  length : qs.length = t
  cells : Cells b qs
  space : b*t ≤ k
  cuts : ∀ i ≤ t, FitsLive (room b k i) (atCut b k B t f w qs h i).1

theorem Layout.fits (e : Layout b k B t f w qs h) : fitsCuts b k B t f w qs h := by
  intro i hi
  have hw : 2^room b k i ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  exact ⟨(e.cuts i hi).1.trans_le hw,(e.cuts i hi).2.trans_le hw⟩

theorem read_image (e : Layout b k B t f w qs h) (i : ℕ) (hi : i ≤ t) :
    let p := imageAt b k B t f w qs h i
    upper (room b k i) p = stack b qs i ∧
      readLive (room b k i) (narrow (cursorWidth t) i) p = liveAt b k B t f w qs h i := by
  have hk := (Nat.mul_le_mul_left b hi).trans e.space
  have hu := stack_lt e.cells i (hi.trans_eq e.length.symm)
  obtain ⟨_,hm,hx,_⟩ := liveAt_fields e.fits i hi
  exact read_store (liveAt b k B t f w qs h i) hk hu
    (hx.trans_lt (e.cuts i hi).2) (hm.trans_lt (e.cuts i hi).1)

theorem firstPrime_image (e : Layout b k B t f w qs h) (i : ℕ) (hi : i < t) :
    firstPrime b i (imageAt b k B t f w qs h (i+1)) =
      (fetch (pack b t qs h).data i).val := by
  have hj := hi.trans_eq e.length.symm
  rw [firstPrime,(read_image e (i+1) hi).1,(unstack e.cells hj).2]
  exact (fetch_eq (pack_spec b qs h e.length.le).1 i hj).2.symm

theorem move_image (e : Layout b k B t f w qs h) (i : ℕ) (hi : i < t)
    (hp : (firstPrime b i (imageAt b k B t f w qs h (i+1))).Prime) :
    move b B (cursorWidth t) (unpriced f) i (imageAt b k B t f w qs h (i+1)) hp =
      imageAt b k B t f w qs h i := by
  let p := imageAt b k B t f w qs h (i+1)
  let q : Entry := ⟨firstPrime b i p,hp⟩
  have he : q = fetch (pack b t qs h).data i := Subtype.ext (firstPrime_image e i hi)
  have hu := (read_image e (i+1) hi).1
  have hr := (read_image e (i+1) hi).2
  have ht := tick_liveAt e.length e.fits i hi
  rw [tick_succ _ _ _ _ _ i (liveAt_fields e.fits (i+1) hi).1] at ht
  change store (room b k i) (upper (room b k (i+1)) p / 2^(2*b))
    (updateLive b B (unpriced f) q (narrow (cursorWidth t) i)
      (readLive (room b k (i+1)) (narrow (cursorWidth t) (i+1)) p)) = _
  rw [he,hu,(unstack e.cells (hi.trans_eq e.length.symm)).1,hr,Option.some.inj ht,imageAt]

/-- Restart from just the double word and workspace at any cursor.
The result includes the same terminal workspace and both registers. -/
theorem restart (e : Layout b k B t f w qs h) (i : ℕ) (hi : i ≤ t) :
    Returns b B (cursorWidth t) (unpriced f) i (imageAt b k B t f w qs h i)
      (liveAt b k B t f w qs h 0) := by
  induction i with
  | zero => exact ⟨True.intro,(read_image e 0 hi).2⟩
  | succ i ih =>
    have hp : (firstPrime b i (imageAt b k B t f w qs h (i+1))).Prime := by
      rw [firstPrime_image e i hi]
      exact (fetch (pack b t qs h).data i).property
    apply Returns.step hp
    rw [move_image e i hi hp]
    exact ih (Nat.le_of_lt hi)

theorem seed_eq (e : Layout b k B t f w qs h) :
    seed b k t w qs = imageAt b k B t f w qs h t := by
  have ht : t < 2^cursorWidth t := Nat.le_pow_clog (by decide : 1 < 2) (t+1)
  have hp := (pack_spec b qs h e.length.le).2.2.1
  have hj : (pack b t qs h).pos = narrow (cursorWidth t) t :=
    Fin.ext ((hp.trans e.length).trans (narrow_ok _ _ ht).symm)
  have hl := load_take e.cells t e.length.symm.le e.space
  rw [List.take_of_length_le e.length.le] at hl
  rw [seed,hl,imageAt,liveAt_start b k B f w qs h e.length,hj]

theorem sweep (e : Layout b k B t f w qs h) :
    Returns b B (cursorWidth t) (unpriced f) t (seed b k t w qs)
      (sweepLive b k B t (unpriced f) w qs h) := by
  rw [seed_eq e,sweepLive_run,← liveAt_start b k B f w qs h e.length,
    resume_liveAt e.length e.fits t le_rfl]
  exact restart e t le_rfl

end DyadicRank.Radix.PrimeTape.Overlay
