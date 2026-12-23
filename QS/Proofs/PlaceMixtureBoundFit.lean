module

public import QS.Proofs.PlaceMixtureBoundRow
import Mathlib.Tactic.Ring

/-! The two-column expansion for the bounded half-speed pole. See also `PlaceTiltLiftTrackFit`.
Both the Laurent variable z=1/k and the variable order for the homogeneous test use k. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor.Bounded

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

def jetSeq (V U : Seq) : ℕ → Seq
  | 0 => U
  | i + 1 => diff V (jetSeq V U i) 0

def Plan.σ (B : Plan) : ℕ → Seq
  | 0 | 1 => scalar (.c 1)
  | 4 => B.X
  | i => if i < 4 then scalar (B.param i) else
    if i < 12 then jetSeq B.V (plus B.X B.V) (i-5) else
    if i < 19 then jetSeq B.V B.U (i-12) else
    if i < 25 then scalar (.c 0) else scalar (B.param i)

def Plan.row (B : Plan) (D : ℤ) (P : CPoly) := boundedRow B.σ D P

def Plan.ric (B : Plan) :=
  let n := scalar (B.param 2)
  let q := plus (times n (plus n (times (scalar (.c (-1))) (times n (powerS Z 4)))))
      (times (times (scalar (.c 2)) n) (times (powerS Z 2) B.U))
  plus (diff B.V B.X 0) (times (scalar (.c (-1))) (plus (times B.X B.X) q))

def model (L : Triple J) (p : ℕ → Formula) : Low.Model :=
  ⟨hom,L.X,L.V,L.U,0,p⟩

def ric (L : Triple J) (p : ℕ → Formula) :=
  let n := J.const (p 2)
  let q := J.plus (hom.mul n (J.plus n (hom.mul (J.const (.c (-1))) (hom.mul n (hom.pow hom.Z 4)))))
      (hom.mul (hom.mul (J.const (.c 2)) n) (hom.mul (hom.pow hom.Z 2) L.U))
  J.plus (hom.diff L.V L.X 0) (hom.mul (J.const (.c (-1))) (J.plus (hom.mul L.X L.X) q))

structure Fit (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F) (e : ℕ → ℂ)
    (f : F) (m : ℕ) (r : ℚ) (d : ℂ) (a b : ℕ → ℂ) (B : Plan)
    (L : Triple J) (q : ℕ → Formula) : Prop where
  step : Step v k⁻¹ f m r d
  motion : Motion h (e 2) x p Y
  rate : b 8 = r
  param : Parameters e a B.param
  lin : Parameters e b q
  X : Track v k⁻¹ f m a b x B.X L.X
  V : Track v k⁻¹ f m a b (p-x) B.V L.V
  U : Track v k⁻¹ f m a b Y B.U L.U

namespace Fit

variable {p u : F} {e : ℕ → ℂ} {B : Plan} {T : Triple J} {q : ℕ → Formula}
  (l : Fit h v x p u e f m r d a b B T q)
include l

theorem dz : h.diff k⁻¹ = -(p-x)*k⁻¹ := by
  rw [h.diff_inv k l.motion.nk,l.motion.speed,mul_div_cancel_left₀ _ l.motion.nk]

theorem speed : p-x ≠ 0 := by
  intro he
  exact h.diff_k_ne (by rw [l.motion.speed,he,mul_zero])

theorem deriv {g : F} (hg : Track v k⁻¹ f m a b g X L) (i : ℕ) :
    Track v k⁻¹ f m a b (h.diff^[i] g) (jetSeq B.V X i)
      (hom.jets T.V L 0 0 i) := by
  induction i with
  | zero => exact hg
  | succ i ih =>
    rw [jetSeq,Spec.jets,mul_zero,zero_add,Function.iterate_succ_apply']
    exact Bounded.deriv l.step l.rate l.dz l.speed l.V ih

theorem param_val (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) :
    Track v k⁻¹ f m a b (algebraMap ℂ F (e i)) (scalar (B.param i)) (J.const (q i)) := by
  rw [← l.param i hi]
  exact Track.const l.step ((l.param i hi).trans (l.lin i hi).symm)

theorem inputs (i : ℕ) :
    Track v k⁻¹ f m a b (k⁻¹ ^ cap weightB i * jet h x p u e i) (B.σ i) ((model T q).σ i) := by
  have hp := l.X.add l.V
  rw [add_sub_cancel] at hp
  have hone : Track v k⁻¹ f m a b 1 (scalar (.c 1)) (J.const (.c 1)) :=
    by simpa using Track.num l.step 1
  have hz : Track v k⁻¹ f m a b 0 (scalar (.c 0)) (J.const (.c 0)) :=
    by simpa using Track.num l.step 0
  match i with
  | 0 => simpa [cap,weightB,weight,jet,Plan.σ,Low.Model.σ,l.motion.nk] using hone
  | 1 => simpa [cap,weightB,weight,jet,Plan.σ,Low.Model.σ,l.motion.nk] using hone
  | 2 => simpa [cap,weightB,weight,jet,Plan.σ,Low.Model.σ,model] using l.param_val 2 (by decide)
  | 3 => simpa [cap,weightB,weight,jet,Plan.σ,Low.Model.σ,model] using l.param_val 3 (by decide)
  | 4 => simpa [cap,weightB,weight,jet,Plan.σ,Low.Model.σ,model] using l.X
  | 5 =>
    rw [show cap weightB 5 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv hp 0
  | 6 =>
    rw [show cap weightB 6 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv hp 1
  | 7 =>
    rw [show cap weightB 7 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv hp 2
  | 8 =>
    rw [show cap weightB 8 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv hp 3
  | 9 =>
    rw [show cap weightB 9 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv hp 4
  | 10 =>
    rw [show cap weightB 10 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv hp 5
  | 11 =>
    rw [show cap weightB 11 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv hp 6
  | 12 =>
    rw [show cap weightB 12 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv l.U 0
  | 13 =>
    rw [show cap weightB 13 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv l.U 1
  | 14 =>
    rw [show cap weightB 14 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv l.U 2
  | 15 =>
    rw [show cap weightB 15 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv l.U 3
  | 16 =>
    rw [show cap weightB 16 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv l.U 4
  | 17 =>
    rw [show cap weightB 17 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv l.U 5
  | 18 =>
    rw [show cap weightB 18 = 0 by decide,zpow_zero,one_mul]
    exact l.deriv l.U 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simpa [cap,weightB,weight,jet,Plan.σ,Low.Model.σ] using hz
  | i + 25 =>
    have h1 : ¬ i+25 < 19 := by omega
    have h2 : ¬ i+25 < 25 := by omega
    have h3 : ¬ i+25 < 12 := by omega
    have h4 : ¬ i+25 < 4 := by omega
    simp only [cap,h1,↓reduceIte,zpow_zero,one_mul]
    change Track v k⁻¹ f m a b (algebraMap ℂ F (e (i+25))) _ _
    rw [Plan.σ,Low.Model.σ] <;> try omega
    simp only [h1,h2,h3,h4,↓reduceIte]
    exact l.param_val _ (by omega)

theorem vanish {P : CPoly} {D : ℤ}
    (hg : Spec.goodRow weightB D P = true) (he : eval (jet h x p u e) P = 0) :
    d * atC a (B.row D P) (m+1) + ((model T q).row D P).val b = 0 := by
  obtain ⟨C,hC,hc⟩ := extract l.step l.inputs hg
  rw [he,mul_zero] at hC
  exact hc ▸ hC.last l.step

theorem ric_track :
    Track v k⁻¹ f m a b 0 B.ric (ric T q) := by
  have hn := l.param_val 2 (by decide)
  have hz : Track v k⁻¹ f m a b k⁻¹ Z hom.Z := Track.param l.step
  have hq := (Track.mul l.step hn (hn.add (Track.mul l.step (Track.num l.step (-1))
      (Track.mul l.step hn (hz.pow l.step 4))))).add
      (Track.mul l.step (Track.mul l.step (Track.num l.step 2) hn)
        (Track.mul l.step (hz.pow l.step 2) l.U))
  have he := (Bounded.deriv l.step l.rate l.dz l.speed l.V l.X).add
    (Track.mul l.step (Track.num l.step (-1)) ((Track.mul l.step l.X l.X).add hq))
  have hr : h.diff x + ((-1 : ℤ) : F) * (x*x +
        (algebraMap ℂ F (e 2) * (algebraMap ℂ F (e 2) + ((-1 : ℤ) : F) *
           (algebraMap ℂ F (e 2)*k⁻¹^4)) +
         ((2 : ℤ) : F)*algebraMap ℂ F (e 2)*(k⁻¹^2*u))) = 0 := by
    rw [l.motion.tilt,div_eq_mul_inv,← inv_pow,← inv_pow]
    push_cast; ring
  rw [hr] at he
  exact he

theorem riccati :
    d * atC a B.ric (m+1) + (ric T q).d.val b = 0 :=
  l.ric_track.last l.step

end Fit
end
end QS.PressurePlace.LiftJet.Line.Taylor.Bounded
