module

public import QS.Proofs.PlaceSpinLiftFast
public import QS.Proofs.ParticularPlaceBound
public import QS.Proofs.PlaceProjection
public import QS.Lib.ParticularPlaceFastShift
import Mathlib.Tactic.Ring

/-! Local row hypotheses with the profile slot meanings retained.
`PlaceProjection` supplies the *same* remainder for both charts. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {a c : ℕ → ℂ}
  {B : Model} {y μ ν r : ℂ}

noncomputable section

structure Local (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F) (c : ℕ → ℂ) : Prop where
  place : IsPlace v
  pole : 1 < v k
  motion : Motion h (c 2) x p Y
  inv : c 2*c 3 = 1
  slot : c 34 = c 32 * (c 3)^2
  q : eval (jet h x p Y c) rowQ = 0
  C : eval (jet h x p Y c) rowC = 0
  m : eval (jet h x p Y c) cleanM = 0
  n : ∃ e, eval (jet h x p Y c) rowN = eval (jet h x p Y e) Lift.remainder ∧
    ∀ i, i < 39 → c i = e i

theorem inputs {d : PressureData} {U : Set ℝ} {s : ℝ} (o : Orbit d U s)
    {v : Valuation (d.germField s) ℤᵐ⁰} (hv : IsPlace v) (hk : 1 < v (d.coord s 0)) :
    Local o.curve v (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s) := by
  refine ⟨hv,hk,o.motion,o.constants_inverse,?_,(raw_germ o.reg o.mem o.part o.rows.1 o.curve).1,
    o.c,?_,Lift.coefficients d s, Lift.n_jet o.reg o.mem o.part o.rows.1
      (fun l hl => (o.rows.2 l hl).2.1) o.curve,?_⟩
  · change ((d.profiles.j₂ / d.profiles.n^2 : ℝ) : ℂ) =
      (d.profiles.j₂ : ℂ) * ((d.profiles.n⁻¹ : ℝ) : ℂ)^2
    rw [div_eq_mul_inv,← inv_pow]; push_cast; rfl
  · rw [clean_eval]; exact m_germ o.reg o.mem o.part o.rows.1 o.curve
  · intro i hi
    unfold Lift.coefficients Lift.args
    rw [ite_eq_right (by omega)]
    rfl

namespace Local

variable (l : Local h v x p Y c)
include l

theorem nz : k⁻¹ ≠ 0 := inv_ne_zero l.motion.nk

theorem sz : v k⁻¹ < 1 := limit_zero.mp (limit_inv_pole l.pole)

theorem fast_bound (hx : v x ≤ 1) (hy : v Y ≤ 1)
    (hl : HasLimit v (k⁻¹ * (p-x)) y) :
    v (k⁻¹ ^ (4 : ℤ) * eval (jet h x p Y c) rowN) ≤ 1 := by
  obtain ⟨e,he,-⟩ := l.n
  rw [he]
  have hv := l.place
  have hn := l.nz
  have hs := l.sz
  have hL : HasLimit v (k⁻¹ * (h.diff k / k)) y := by
    rw [l.motion.speed,mul_div_cancel_left₀ _ l.motion.nk]; exact hl
  have hS := h.scale hv hn hs l.motion.nk (ord_ne_of_pole l.pole) (hL.reg hv)
  have hX : HasLimit v (k⁻¹ * x) 0 :=
    limit_zero.mpr (by rw [mul_comm]; exact mul_small hx hs)
  have hP := hl.add hX
  rw [← mul_add,sub_add_cancel,add_zero] at hP
  obtain ⟨T,hT⟩ := h.residue hv hy
  obtain ⟨X,hx'⟩ := h.residue hv hx
  have hc : Chart v k⁻¹ k⁻¹ (weight 1 1 0) flat (jet h x p Y e)
      (amplitudes e 1 0 y T y 0) := by
    rw [flat_eq]
    apply chart e hn hn hs hs
    · simpa using hS
    · simpa using h.log_inv l.motion.nk hL
    · have h1 : h.diff 1 = 0 := by simpa using h.diff_const 1
      simp [h1,HasLimit]
    · simp [l.motion.nk,HasLimit]
    · exact one_ne_zero
    · simpa using hX
    · simpa using hP
    · simpa using hT
  have hd : Chart v k⁻¹ k⁻¹ (fun i => if i = 4 then 0 else weight 1 1 0 i)
      flat (jet h x p Y e) (fun i => if i = 4 then X else amplitudes e 1 0 y T y 0 i) := by
    refine ⟨hv,hn,hn,hs,hs,fun i => ?_⟩
    by_cases hi : i = 4
    · subst i; simpa [cap,flat,jet] using hx'
    simpa [cap,hi] using hc.limits i
  simpa only [zpow_zero,one_mul] using (hd.top_limit Lift.fast_degree).reg hv

theorem fast_n (hx : v x ≤ 1) (hy : v Y ≤ 1) (hl : HasLimit v (k⁻¹*(p-x)) y)
    (ht : Model.Fit h x p Y B a c (Rep v u w f))
    (hf : Frame h v k⁻¹ u w f μ ν r) (hz : v (k⁻¹^3) < v f)
    (hg : Spec.goodRow B.W 7 rowN = true) : (B.row 7 rowN).val a = 0 := by
  obtain ⟨b,hb,he⟩ := ht.act.extract l.nz ht.short ht.inputs hg
  rw [Model.row,← he]
  apply hb.last hf
  have hk := smaller (l.fast_bound hx hy hl) hz
  rw [mul_right_comm, ← zpow_natCast, ← zpow_add₀ l.nz] at hk
  exact hk

end Local
end
end QS.PressurePlace.LiftJet
