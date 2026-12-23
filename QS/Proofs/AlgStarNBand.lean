module

public import QS.Proofs.AlgStarNJets
import QS.Lib.CertSum

/-! Evaluate the two surviving bands of the signed lift directly
on the polynomial jets. The source inputs are NRow.ordinary and
NRow.paired. No precomputed jet or coefficient tables are needed. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Normalization

open ActiveClock Packed Cert
open Packed renaming v → symbol

noncomputable section

def up := plus (const 1) (symbol 1)
def down := plus (const 1) (Packed.neg (symbol 1))
def half := times (const 96) (symbol 9)
def left (i : ℕ) := times (signedJet leftRate i) half
def right (i : ℕ) := times (signedJet rightRate i) half

def first (pair : Bool) (i : ℕ) :=
  if pair then left i else plus (times up (left i)) (times down (right i))

def second (pair : Bool) (i : ℕ) :=
  if pair then right i else times (symbol 8) (plus (times down (right i))
    (Packed.neg (times up (left i))))

/-- Keep the original indices 25 and higher. The two frequency slots
move to 10 and 11. Slot 8 carries j and slot 9 carries 1/192. -/
def entry (pair : Bool) (i : ℕ) :=
  if i < 2 then const 1
  else if i < 4 then symbol (i+8)
  else if i = 4 then symbol 0
  else if i < 12 then first pair (i-5)
  else if i < 19 then second pair (i-12)
  else if i = 19 && pair then symbol 8
  else if i < 25 then raw []
  else symbol i

def monomial (u : ℕ → Packed) (m : ℕ) : ℕ → Packed
  | 0 => const 1
  | i+1 =>
    let p := monomial u m i
    if digit m i = 0 then p else times p (power (u i) (digit m i))

/-- A positive k² supplies the curvature factor in the ordinary band.
For the paired band remove one jet factor of each sign. -/
def factor (pair : Bool) (m : ℕ) :=
  if pair then times (power up (NRow.plusCount m - 1)) (power down (NRow.minusCount m - 1))
  else times (symbol 5) (power (times (symbol 5) (plus (const 1) (Packed.neg (Packed.sq (symbol 1)))))
    (digit m 0 / 2 - 1))

def survives (m : ℕ) := Nat.beq (NRow.degree m) 7 && Nat.beq (digit m 1) 0

/-- Each kept code is checked to have at most 39 base-256 digits. -/
def term (pair : Bool) (a : ℤ × ℕ) :=
  let p := times (const a.1) (times (factor pair a.2) (monomial (entry pair) a.2 39))
  Packed.mk p.terms (p.ok && Nat.blt a.2 (256^39))

def band (pair : Bool) (p : CPoly) :=
  collect ((p.filter fun a => survives a.2).map (term pair))

def source := plus (band false NRow.ordinary) (band true NRow.paired)

open NRow (euler jet)

variable {K : Type} [Field K]
variable {p : Input K} {j w : PowerSeries K} {f : ℕ → PowerSeries K}

private theorem one_gives {A : Type} [CommRing A] (z : ℕ → A) :
    Gives z (const 1) 1 := by simpa using num z 1

private theorem zero_gives {A : Type} [CommRing A] (z : ℕ → A) :
    Gives z (raw []) 0 := fun _ => eval_nil z

private theorem up_gives (z : ℕ → PowerSeries K) : Gives z up (1+z 1) :=
  (one_gives z).add (var z 1)

private theorem down_gives (z : ℕ → PowerSeries K) : Gives z down (1-z 1) := by
  rw [sub_eq_add_neg]
  exact (one_gives z).add (var z 1).neg

def inputs (p : Input K) (j w : PowerSeries K) (f : ℕ → PowerSeries K) (pair : Bool) :=
  let r := fun i => jet euler p.L (p.a-p.b) i * (96*w)
  let q := fun i => jet euler p.L (p.a+p.b) i * (96*w)
  NRow.slots 1 1 p.x (if pair then j else 0)
    (fun i => if pair then r i else (1+p.t)*r i + (1-p.t)*q i)
    (fun i => if pair then q i else j*((1-p.t)*q i - (1+p.t)*r i)) f

theorem entry_gives (hf : p.Flow) (hw : 192*w = 1) (pair : Bool) (i : ℕ) :
    Gives (point p j w f) (entry pair i) (inputs p j w f pair i) := by
  let z := point p j w f
  let r := fun i => jet euler p.L (p.a-p.b) i * (96*w)
  let q := fun i => jet euler p.L (p.a+p.b) i * (96*w)
  have he : Gives z half (96*w) := by
    have he := (num z 96).mul (var z 9)
    rw [Int.cast_ofNat] at he
    exact he
  have hr (k : ℕ) : Gives z (left k) (r k) := (left_gives hf hw k).mul he
  have hq (k : ℕ) : Gives z (right k) (q k) := (right_gives hf hw k).mul he
  have h1 (k : ℕ) : Gives z (first pair k)
      (if pair then r k else (1+p.t)*r k + (1-p.t)*q k) := by
    unfold first
    split
    · exact hr k
    exact ((up_gives z).mul (hr k)).add ((down_gives z).mul (hq k))
  have h2 (k : ℕ) : Gives z (second pair k)
      (if pair then q k else j*((1-p.t)*q k - (1+p.t)*r k)) := by
    unfold second
    split
    · exact hq k
    rw [sub_eq_add_neg ((1-p.t)*q k)]
    exact (var z 8).mul (((down_gives z).mul (hq k)).add ((up_gives z).mul (hr k)).neg)
  match i with
  | 0 | 1 => exact one_gives z
  | 2 => exact var z 10
  | 3 => exact var z 11
  | 4 => exact var z 0
  | 5 => exact h1 0
  | 6 => exact h1 1
  | 7 => exact h1 2
  | 8 => exact h1 3
  | 9 => exact h1 4
  | 10 => exact h1 5
  | 11 => exact h1 6
  | 12 => exact h2 0
  | 13 => exact h2 1
  | 14 => exact h2 2
  | 15 => exact h2 3
  | 16 => exact h2 4
  | 17 => exact h2 5
  | 18 => exact h2 6
  | 19 =>
    cases pair
    · exact zero_gives z
    · exact var z 8
  | 20 | 21 | 22 | 23 | 24 => exact zero_gives z
  | i+25 =>
    simp only [entry,show ¬i+25 < 2 by omega,show ¬i+25 < 4 by omega,show i+25 ≠ 4 by omega,
      show ¬i+25 < 12 by omega,show ¬i+25 < 19 by omega,show i+25 ≠ 19 by omega,
      show ¬i+25 < 25 by omega,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact var z (i+25)

section Weight

variable {A : Type} [CommRing A] {z a : ℕ → A} {u : ℕ → Packed} {m : ℕ}
    {pair : Bool} {P : CPoly}

private theorem monomial_gives (h : ∀ i, Gives z (u i) (a i)) (hm : m < 256^39) :
    Gives z (monomial u m 39) (mono a m) := by
  have hp (n : ℕ) : Gives z (monomial u m n) (∏ i ∈ Finset.range n, a i ^ digit m i) := by
    induction n with
    | zero => rw [monomial,Finset.range_zero,Finset.prod_empty]; exact one_gives z
    | succ i ih =>
      rw [monomial,Finset.prod_range_succ]
      split
      · next he => rw [he,pow_zero,mul_one]; exact ih
      exact ih.mul (power_gives (h i) _)
  rw [RowLift.mono_eq_prod_lt _ hm]
  exact hp 39

/-- The non-paired band has a positive k exponent in weight seven. -/
private theorem bounds (h : NRow.fits pair P = true) {b : ℤ × ℕ} (hb : b ∈ P) :
    NRow.degree b.2 ≤ 7 ∧ digit b.2 1 % 2 = 0 ∧
      (pair = false → 0 < digit b.2 0 ∨ NRow.degree b.2 ≤ 5) := by
  have he := List.all_eq_true.mp h b hb
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at he
  refine ⟨he.1.2,he.1.1.2,?_⟩
  rintro rfl
  simpa only [Bool.cond_false,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] using he.2

private theorem scale_zero (h : NRow.fits pair P = true) {b : ℤ × ℕ} (hb : b ∈ P)
    (hz : survives b.2 ≠ true) (y t : A) : NRow.scale pair 0 0 y t b.2 = 0 := by
  obtain ⟨hd,hl,_⟩ := bounds h hb
  simp only [ne_eq,survives,Bool.and_eq_true,Nat.beq_eq] at hz
  unfold NRow.scale
  by_cases hu : digit b.2 1 = 0
  · have hc : 7-NRow.degree b.2 ≠ 0 := by omega
    rw [zero_pow hc]
    split_ifs <;> simp
  rw [zero_pow (show digit b.2 1/2 ≠ 0 by omega),zero_mul]

/-- At c=ℓ=0 the row can be evaluated on just the top-weight terms
with no inverse-curvature digit. -/
theorem restrict_sum (h : NRow.fits pair P = true) (y t : A) (a : ℕ → A) :
    NRow.sum pair 0 0 y t a P =
      NRow.sum pair 0 0 y t a (P.filter fun b => survives b.2) := by
  induction P with
  | nil => rfl
  | cons b P ih =>
    have hp : NRow.fits pair P = true := (Bool.and_eq_true_iff.mp h).2
    rw [List.filter_cons]
    split
    · simp only [NRow.sum,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih hp]
    next hz =>
      simp only [NRow.sum,List.map_cons,List.sum_cons] at ih ⊢
      rw [scale_zero h List.mem_cons_self hz,zero_mul,mul_zero,zero_add,ih hp]

end Weight

private theorem factor_gives {pair : Bool} {P : CPoly} (h : NRow.fits pair P = true)
    {b : ℤ × ℕ} (hb : b ∈ P) (hs : survives b.2 = true) :
    Gives (point p j w f) (factor pair b.2) (NRow.scale pair 0 0 p.y p.t b.2) := by
  let z := point p j w f
  simp only [survives,Bool.and_eq_true,Nat.beq_eq] at hs
  rw [NRow.scale,hs.1,hs.2,Nat.zero_div,Nat.sub_self,pow_zero,one_mul]
  cases pair with
  | false =>
    have hd := ((bounds h hb).2.2 rfl).resolve_right (by omega)
    simp only [Bool.false_eq_true,↓reduceIte,hd,one_mul]
    have hn : Gives z (plus (const 1) (Packed.neg (Packed.sq (Packed.v 1)))) (1-p.t^2) := by
      rw [sub_eq_add_neg]
      exact (one_gives z).add (var z 1).square.neg
    exact (var z 5).mul (power_gives ((var z 5).mul hn) _)
  | true =>
    simp only [↓reduceIte,one_mul]
    exact (power_gives (up_gives z) _).mul (power_gives (down_gives z) _)

private theorem guarded {A : Type} [CommRing A] {z : ℕ → A} {p : Packed} {a : A} {v : Bool}
    (h : v = true → Gives z p a) : Gives z ⟨p.terms, p.ok && v⟩ a := by
  intro ho
  exact h (Bool.and_eq_true_iff.mp ho).2 (Bool.and_eq_true_iff.mp ho).1

theorem band_gives {pair : Bool} {P : CPoly} (h : NRow.fits pair P = true) (hf : p.Flow)
    (hw : 192*w = 1) : Gives (point p j w f) (band pair P)
      (NRow.sum pair 0 0 p.y p.t (inputs p j w f pair) P) := by
  intro ho
  rw [restrict_sum h,band,collect_val ho,List.map_map]
  unfold NRow.sum
  congr 1
  apply List.map_congr_left
  intro b hb
  have ht : (term pair b).ok = true :=
    List.all_eq_true.mp ho _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
  obtain ⟨hb',hs⟩ := List.mem_filter.mp hb
  have hg := factor_gives (p := p) (j := j) (w := w) (f := f) h hb' hs
  have he := entry_gives (j := j) (f := f) hf hw pair
  have hv := guarded (z := point p j w f) (p := times (const b.1)
      (times (factor pair b.2) (monomial (entry pair) b.2 39)))
    (v := Nat.blt b.2 (256^39))
    (fun hm => (num _ b.1).mul (hg.mul (monomial_gives he (Nat.blt_eq.mp hm))))
  exact hv ht

theorem source_gives (hf : p.Flow) (hw : 192*w = 1) :
    Gives (point p j w f) source (NRow.formula 0 0 p.y p.x p.t j (96*w) f
      (jet euler p.L (p.a-p.b)) (jet euler p.L (p.a+p.b))) :=
  (band_gives (j := j) (f := f) NRow.plain hf hw).add (band_gives NRow.mixed hf hw)

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Normalization
