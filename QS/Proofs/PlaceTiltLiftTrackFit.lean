module

public import QS.Proofs.PlaceTiltLiftTrackRow
import Mathlib.Tactic.Ring

/-! The two-column expansion for the normalized motion and its jet.
The first column is a proposed series. The second uses the same
homogeneous model as the indicial test at order one. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y : F} {h : Curve F k} {a b : ℕ → ℂ}
  {X Y : Seq} {L H : J} {m : ℕ} {r : ℚ} {d : ℂ}

structure Plan where
  X : Seq
  V : Seq
  U : Seq
  param : ℕ → Formula

def Plan.σ (B : Plan) : ℕ → Seq
  | 0 | 1 => scalar (.c 1)
  | 4 => B.X
  | i => if i < 4 then scalar (B.param i) else
    if i < 12 then jets B.V (plus B.X B.V) 1 (i-5) else
    if i < 19 then jets B.V B.U 1 (i-12) else
    if i < 25 then scalar (.c 0) else scalar (B.param i)

def Plan.row (B : Plan) (D : ℤ) (P : CPoly) := Taylor.row B.σ D P

def Plan.ric (B : Plan) :=
  let n := scalar (B.param 2)
  let q := times (powerS Z 2)
    (plus (times n (plus n (times (scalar (.c (-1))) (times n (powerS Z 4)))))
      (times (times (scalar (.c 2)) n) (times Z B.U)))
  plus (diff B.V B.X 1) (times (scalar (.c (-1))) (plus (times B.X B.X) q))

def model (L : Triple J) (p : ℕ → Formula) : Model :=
  ⟨hom,L.X,L.V,L.U,1,p⟩

structure Fit (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F) (e : ℕ → ℂ)
    (f : F) (m : ℕ) (r : ℚ) (d : ℂ) (a b : ℕ → ℂ) (B : Plan)
    (L : Triple J) (q : ℕ → Formula) : Prop where
  step : Step v k⁻¹ f m r d
  motion : Motion h (e 2) x p Y
  rate : b 8 = r
  param : Parameters e a B.param
  lin : Parameters e b q
  X : Track v k⁻¹ f m a b (k⁻¹*x) B.X L.X
  V : Track v k⁻¹ f m a b (k⁻¹*(p-x)) B.V L.V
  U : Track v k⁻¹ f m a b (k⁻¹*Y) B.U L.U

namespace Fit

variable {p u : F} {e : ℕ → ℂ} {B : Plan} {T : Triple J} {q : ℕ → Formula}
  (l : Fit h v x p u e f m r d a b B T q)
include l

theorem dz : h.diff k⁻¹ = -(p-x)*k⁻¹ := by
  rw [h.diff_inv k l.motion.nk,l.motion.speed,mul_div_cancel_left₀ _ l.motion.nk]

theorem speed : p-x ≠ 0 := by
  intro he
  exact h.diff_k_ne (by rw [l.motion.speed,he,mul_zero])

theorem deriv {g : F} (hg : Track v k⁻¹ f m a b (k⁻¹*g) X L) (i : ℕ) :
    Track v k⁻¹ f m a b (k⁻¹^(1+i) * h.diff^[i] g) (jets B.V X 1 i)
      (hom.jets T.V L 1 1 i) := by
  induction i with
  | zero => simpa [jets,Spec.jets] using hg
  | succ i ih =>
    rw [jets,Spec.jets,mul_one,Function.iterate_succ_apply',← add_assoc]
    exact Track.deriv l.step l.rate l.dz l.speed (by rw [pow_one]; exact l.V) ih

theorem param_val (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) :
    Track v k⁻¹ f m a b (algebraMap ℂ F (e i)) (scalar (B.param i)) (J.const (q i)) := by
  rw [← l.param i hi]
  exact Track.const l.step ((l.param i hi).trans (l.lin i hi).symm)

theorem inputs (i : ℕ) :
    Track v k⁻¹ f m a b (k⁻¹ ^ cap W i * jet h x p u e i) (B.σ i) ((model T q).σ i) := by
  have hp := l.X.add l.V
  rw [← mul_add, add_sub_cancel] at hp
  have hone : Track v k⁻¹ f m a b 1 (scalar (.c 1)) (J.const (.c 1)) :=
    by simpa using Track.num l.step 1
  have hz : Track v k⁻¹ f m a b 0 (scalar (.c 0)) (J.const (.c 0)) :=
    by simpa using Track.num l.step 0
  match i with
  | 0 => simpa [cap,W,weight,jet,Plan.σ,Model.σ,l.motion.nk] using hone
  | 1 => simpa [cap,W,weight,jet,Plan.σ,Model.σ,l.motion.nk] using hone
  | 2 => simpa [cap,W,weight,jet,Plan.σ,Model.σ,model] using l.param_val 2 (by decide)
  | 3 => simpa [cap,W,weight,jet,Plan.σ,Model.σ,model] using l.param_val 3 (by decide)
  | 4 => simpa [cap,W,weight,jet,Plan.σ,Model.σ,model] using l.X
  | 5 =>
    rw [show cap W 5 = ((1+0 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv hp 0
  | 6 =>
    rw [show cap W 6 = ((1+1 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv hp 1
  | 7 =>
    rw [show cap W 7 = ((1+2 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv hp 2
  | 8 =>
    rw [show cap W 8 = ((1+3 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv hp 3
  | 9 =>
    rw [show cap W 9 = ((1+4 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv hp 4
  | 10 =>
    rw [show cap W 10 = ((1+5 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv hp 5
  | 11 =>
    rw [show cap W 11 = ((1+6 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv hp 6
  | 12 =>
    rw [show cap W 12 = ((1+0 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv l.U 0
  | 13 =>
    rw [show cap W 13 = ((1+1 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv l.U 1
  | 14 =>
    rw [show cap W 14 = ((1+2 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv l.U 2
  | 15 =>
    rw [show cap W 15 = ((1+3 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv l.U 3
  | 16 =>
    rw [show cap W 16 = ((1+4 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv l.U 4
  | 17 =>
    rw [show cap W 17 = ((1+5 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv l.U 5
  | 18 =>
    rw [show cap W 18 = ((1+6 : ℕ) : ℤ) by decide, zpow_natCast]
    exact l.deriv l.U 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simpa [cap,W,weight,jet,Plan.σ,Model.σ] using hz
  | i + 25 =>
    have h1 : ¬ i+25 < 19 := by omega
    have h2 : ¬ i+25 < 25 := by omega
    have h3 : ¬ i+25 < 12 := by omega
    have h4 : ¬ i+25 < 4 := by omega
    simp only [cap,h1,↓reduceIte,zpow_zero,one_mul]
    change Track v k⁻¹ f m a b (algebraMap ℂ F (e (i+25))) _ _
    rw [Plan.σ,Model.σ] <;> try omega
    simp only [h1,h2,h3,h4,↓reduceIte]
    exact l.param_val _ (by omega)

theorem vanish {P : CPoly} {D : ℤ}
    (hg : Spec.goodRow W D P = true) (he : eval (jet h x p u e) P = 0) :
    d * atC a (B.row D P) (m+1) + ((model T q).row D P).val b = 0 := by
  obtain ⟨C,hC,hc⟩ := Track.extract l.step l.inputs hg
  rw [he,mul_zero] at hC
  exact hc ▸ hC.last l.step

theorem riccati :
    d * atC a B.ric (m+1) + (model T q).ric.d.val b = 0 := by
  have hn := l.param_val 2 (by decide)
  have hz : Track v k⁻¹ f m a b k⁻¹ Z hom.Z := Track.param l.step
  have hq := Track.mul l.step (hz.pow l.step 2)
    ((Track.mul l.step hn (hn.add (Track.mul l.step (Track.num l.step (-1))
      (Track.mul l.step hn (hz.pow l.step 4))))).add
      (Track.mul l.step (Track.mul l.step (Track.num l.step 2) hn) (Track.mul l.step hz l.U)))
  have hV := l.V
  have hX := l.X
  rw [← pow_one k⁻¹] at hV hX
  conv at hV => arg 2; rw [pow_one]
  conv at hX => arg 2; rw [pow_one]
  have he := (Track.deriv l.step l.rate l.dz l.speed hV hX).add
    (Track.mul l.step (Track.num l.step (-1)) ((Track.mul l.step l.X l.X).add hq))
  have hr : k⁻¹^(1+1)*h.diff x +
      ((-1 : ℤ) : F) * (k⁻¹*x*(k⁻¹*x) + k⁻¹^2 *
        (algebraMap ℂ F (e 2) * (algebraMap ℂ F (e 2) + ((-1 : ℤ) : F) *
           (algebraMap ℂ F (e 2)*k⁻¹^4)) +
         ((2 : ℤ) : F)*algebraMap ℂ F (e 2)*(k⁻¹*(k⁻¹*u)))) = 0 := by
    rw [l.motion.tilt,div_eq_mul_inv,← inv_pow,← inv_pow]
    push_cast; ring
  rw [hr] at he
  exact he.last l.step

end Fit
end
end QS.PressurePlace.LiftJet.Line.Taylor
