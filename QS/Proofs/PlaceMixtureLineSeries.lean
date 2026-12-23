module

public import QS.Proofs.PlaceMixtureLineLift
import Mathlib.Tactic.Ring

/-! Lift the scaled triple to any finite order. As at the half-speed
pole, all three residuals and Riccati are supplied to the checker
before solving a single ordinary-order equation. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Mix

open Formula Cert Face Rows Taylor Line.Bounded
open Taylor.Bounded (pack packed Series extend vanish_early)
open scoped LaurentSeries WithZero

noncomputable section

def Solves (e : ℕ → ℂ) (s : Series) (m : ℕ) : Prop :=
  let a := pack e s
  ∀ i ≤ m, atC a series.ric i = 0 ∧ atC a (series.row 4 rowQ) i = 0 ∧
    atC a (series.row 5 rowC) i = 0 ∧ atC a (series.row 4 leanM) i = 0

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f : F} {h : Curve F k} {e : ℕ → ℂ}
  {A d : ℂ} {s : Series} {m : ℕ} {r : ℚ}

structure Close (v : Valuation F ℤᵐ⁰) (k x p Y : F) (e : ℕ → ℂ) (A : ℂ)
    (s : Series) (m : ℕ) : Prop where
  head : s 0 = ⟨A,A,0⟩
  X : v (k⁻¹*x-cut k⁻¹ (pack e s) series.X m) < v (k⁻¹^m)
  V : v (k⁻¹*(p-x)-cut k⁻¹ (pack e s) series.V m) < v (k⁻¹^m)
  U : v (k⁻¹*Y-cut k⁻¹ (pack e s) series.U m) < v (k⁻¹^m)

theorem next (l : Base h v x p Y e A 0) (hy : casesY (A^2))
    (hl : Close v k x p Y e A s m) :
    ∃ w, Change v k x p Y e s m (k⁻¹^(m+1)) w := by
  obtain ⟨f,r,d,X,V,U,st,hx,hv,hu,H⟩ := choose h l.place l.nz l.sz hl.X hl.V hl.U
  have hw : Change v k x p Y e s m f ⟨X,V,U⟩ := ⟨hx,hv,hu⟩
  rcases H with ⟨_,rfl,_⟩|⟨rfl,hm,hr,hz⟩
  · exact ⟨_,hw⟩
  exact (hz (no_frac l hy hl.head st hm hr hw)).elim

theorem close (l : Base h v x p Y e A 0) (hy : casesY (A^2)) (m : ℕ) :
    ∃ s, Close v k x p Y e A s m := by
  induction m with
  | zero =>
    let s : Series := fun _ => ⟨A,A,0⟩
    refine ⟨s,rfl,?_,?_,?_⟩
    · rw [Taylor.cut,series,(packed e s 0).1,pow_zero,map_one]; exact l.tilt
    · rw [Taylor.cut,series,(packed e s 0).2.1,pow_zero,map_one]; exact l.speed
    rw [Taylor.cut,series,(packed e s 0).2.2.1,pow_zero,map_one]; exact l.spin
  | succ m ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨w,hw⟩ := next l hy hs
    let s' := fun i => if i ≤ m then s i else w
    have hu (i : ℕ) (hi : i ≤ m) : s' i = s i := ite_eq_left hi
    have he : s' (m+1) = w := ite_eq_right (by omega)
    refine ⟨s',(hu 0 (Nat.zero_le _)).trans hs.head,?_,?_,?_⟩
    · apply extend l.nz _ _ hw.X
      · intro i hi; rw [series,(packed e s' i).1,hu i hi,(packed e s i).1]
      rw [series,(packed e s' _).1,he]
    · apply extend l.nz _ _ hw.V
      · intro i hi; rw [series,(packed e s' i).2.1,hu i hi,(packed e s i).2.1]
      rw [series,(packed e s' _).2.1,he]
    apply extend l.nz _ _ hw.U
    · intro i hi; rw [series,(packed e s' i).2.2.1,hu i hi,(packed e s i).2.2.1]
    rw [series,(packed e s' _).2.2.1,he]

/-- Retain the whole Taylor column in PlaceTiltLiftTrackFit.Fit.riccati. -/
theorem ric_track {a b : ℕ → ℂ} {B : Plan} {T : Triple J} {q : ℕ → Formula} {u : F}
    (l : Fit h v x p u e f m r d a b B T q) :
    Track v k⁻¹ f m a b 0 B.ric (Taylor.model T q).ric := by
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
  exact he

theorem lift (l : Base h v x p Y e A 0) (hy : casesY (A^2)) (m : ℕ) :
    ∃ s : Series, s 0 = ⟨A,A,0⟩ ∧ Solves e s m := by
  obtain ⟨s,hs⟩ := close l hy (m+1)
  have st : Step v k⁻¹ (k⁻¹^(m+1)) m (m+1) 1 := by
    have nn := pow_ne_zero (m+1) l.nz
    refine ⟨l.place,l.nz,l.sz,nn,?_,?_,?_⟩
    · rw [pow_succ,map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ l.nz))) l.sz
    · rw [div_self nn]; simp [HasLimit]
    rw [(ord_isOrder v).pow l.nz,mul_div_cancel_right₀ _ ((ord_pos l.nz).mpr l.sz).ne']
    push_cast; rfl
  have H := fit l (w := ⟨0,0,0⟩) hs.head st last
    (by simpa using hs.X) (by simpa using hs.V) (by simpa using hs.U) rfl
  have row {R : CPoly} {D : ℤ} (hb : Spec.goodRow W D R = true) (he : eval (jet h x p Y e) R = 0) :
      ∀ i ≤ m, atC (pack e s) (series.row D R) i = 0 := by
    obtain ⟨_,hh,_⟩ := Track.extract st H.inputs hb
    rw [he,mul_zero] at hh
    exact vanish_early st hh
  exact ⟨s,hs.head,fun i hi => ⟨vanish_early st (ric_track H) i hi,row I.q_bound l.q i hi,
    row I.c_bound l.C i hi,row m_bound l.m i hi⟩⟩

end
end QS.PressurePlace.LiftJet.Line.Mix
