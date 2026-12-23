module

public import QS.Proofs.AlgFastRowsCode
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Multiplication followed by discarding terms beyond the
requested precision. All products check for digit carries. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

def timesCut (c : Cut) (p q : Packed) : Packed :=
  let r := times p q
  ⟨trim c r.terms,r.ok⟩

def power (c : Cut) (p : Packed) : ℕ → Packed :=
  Nat.rec (const 1) fun _ v => timesCut c v p

def good (c : Cut) (i : ℕ) (p : Packed) : Bool := p.ok && test c i p.terms

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {c : Cut} {y : ℕ → F}
  {p q : Packed} {f g : F⸨X⸩}

structure Approx (c : Cut) (b : Budget F) (y : ℕ → F) (p : Packed) (f : F⸨X⸩) : Prop where
  bound : Bound b c.n 0 f
  error : Bound b c.n c.d (f - val (atZ y) p)

def Rep (c : Cut) (b : Budget F) (y : ℕ → F) (p : Packed) (f : F⸨X⸩) : Prop :=
  p.ok = true → Approx c b y p f

theorem Approx.bounded (h : Approx c b y p f) : Bound b c.n 0 (val (atZ y) p) := by
  simpa using h.bound.sub (h.error.weaken (by omega : (0:ℤ) ≤ c.d))

namespace Rep

theorem exactVal (h : Gives (atZ y) p f) (hb : Bound b c.n 0 f) : Rep c b y p f := by
  intro hp
  refine ⟨hb,?_⟩
  rw [h hp,sub_self]
  exact .zero

theorem rawVal (h : Values c b y) (hp : good c 0 p = true) : Rep c b y p (val (atZ y) p) := by
  rw [good,Bool.and_eq_true] at hp
  exact exactVal (fun _ => rfl) (by simpa only [val,Nat.cast_zero] using h.tested hp.2)

theorem vZ (h : Values c b y) : Rep c b y (v 0) (mon F 1) := by
  have he : atZ y 0 = mon F 1 := by rw [atZ,h.one]; rfl
  rw [← he]
  exact exactVal (var _ _) (by rw [he]; exact (Bound.monomial (by decide)).weaken (by decide))

theorem int (c : Cut) (b : Budget F) (y : ℕ → F) (k : ℤ) :
    Rep c b y (const k) k := exactVal (num _ _) (.int _)

theorem one (c : Cut) (b : Budget F) (y : ℕ → F) :
    Rep c b y (const 1) 1 := by simpa using int c b y 1

theorem zero (c : Cut) (b : Budget F) (y : ℕ → F) :
    Rep c b y (raw []) 0 :=
  exactVal (fun _ => eval_nil _) .zero

theorem add (h : Rep c b y p f) (k : Rep c b y q g) : Rep c b y (plus p q) (f+g) := by
  intro hp
  simp only [plus,Bool.and_eq_true] at hp
  refine ⟨(h hp.1).bound.add (k hp.2).bound,?_⟩
  rw [show val (atZ y) (plus p q) = val (atZ y) p + val (atZ y) q from eval_addP _ _ _,
    add_sub_add_comm]
  exact (h hp.1).error.add (k hp.2).error

theorem neg (h : Rep c b y p f) : Rep c b y (Packed.neg p) (-f) := by
  intro hp
  refine ⟨(h hp).bound.neg,?_⟩
  rw [show val (atZ y) (Packed.neg p) = -val (atZ y) p from eval_negP _ _,
    show -f - -val (atZ y) p = -(f-val (atZ y) p) by ring]
  exact (h hp).error.neg

theorem mul (h : Rep c b y p f) (k : Rep c b y q g) (hv : Values c b y) :
    Rep c b y (timesCut c p q) (f*g) := by
  intro hp
  simp only [timesCut,times,Bool.and_eq_true] at hp
  have ha := h hp.1.1
  have hb := k hp.1.2
  refine ⟨ha.bound.mul₀ hb.bound,?_⟩
  have he := hv.trimmed (mulP p.terms q.terms)
  rw [eval_mulP _ _ _ hp.2] at he
  convert ((ha.error.mul₀ hb.bound).add (hb.error.mul₀ ha.bounded)).add he using 1
  simp only [timesCut,times,val]
  ring

theorem pow (h : Rep c b y p f) (hv : Values c b y) (k : ℕ) :
    Rep c b y (power c p k) (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one _ _ _
  | succ k ih => rw [pow_succ]; exact ih.mul h hv

theorem finish {d : ℕ} (h : Rep c b y p f) (hv : Values c b y)
    (hd : d ≤ c.d) (hp : good c d p = true) : Bound b c.n d f := by
  rw [good,Bool.and_eq_true] at hp
  have he := (h hp.1).error.weaken (Int.ofNat_le.mpr hd)
  simpa only [val,sub_add_cancel] using he.add (hv.tested hp.2)

end Rep

end

end QS.ParticularAlg.Fast.Rows.Code
