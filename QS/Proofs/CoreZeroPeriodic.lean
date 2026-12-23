module

public import QS.Proofs.CoreZeroCalculus
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One-dimensional estimates on the quotient. The mean of a derivative vanishes. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


variable {a b c : Q}

theorem mvt {f g : ℝ → ℝ} (d : ∀ t ∈ times, HasDerivAt f (g t) t)
    {s t : ℝ} (hs : s ∈ times) (ht : t ∈ times) (le : s ≤ t) :
    ∃ r ∈ Icc s t, f t - f s = g r * (t-s) := by
  rcases le.eq_or_lt with h | h
  · subst t; exact ⟨s,⟨le_rfl,le_rfl⟩,by simp⟩
  have m : Icc s t ⊆ times := Icc_subset_Icc hs.1 ht.2
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun _ hx => (d _ (m hx)).continuousAt.continuousWithinAt)
    (fun _ hx => d _ (m (Ioo_subset_Icc_self hx)))
  exact ⟨r,Ioo_subset_Icc_self hr,((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩

def Still (a : Q) : Prop :=
  ∀ f : signals, cl f = a → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ t ∈ times, ∀ s ∈ times, |f.val (n,t) - f.val (n,s)| ≤ ε

theorem still_of (f : signals) (h : cl f = a)
    (p : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ times, |f.val (n,t) - f.val (n,0)| ≤ ε) :
    Still a := by
  intro g hg ε he
  have q := (cl_eq g f).mp (hg.trans h.symm)
  have hp : 0 < ε/4 := by positivity
  filter_upwards [q.event hp,p _ hp] with n hn h0 t ht s hs
  have i := abs_le.mp (hn _ ht)
  have j := abs_le.mp (hn _ hs)
  simp only [Pi.sub_apply] at i j
  exact abs_le.mpr ⟨by linarith [abs_le.mp (h0 t ht),abs_le.mp (h0 s hs)],
    by linarith [abs_le.mp (h0 t ht),abs_le.mp (h0 s hs)]⟩

theorem Still.zero (h : Still a) (p : Start a) : a = 0 := by
  obtain ⟨f,hf,lim⟩ := p
  rw [← hf,cl_zero]
  refine small_of_event fun ε he => ?_
  have hp := half_pos he
  filter_upwards [h f hf _ hp, lim.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < ε/2 by simpa))] with n hn h0 t ht
  have ht' := abs_le.mp (hn t ht 0 times_left)
  have hs := abs_le.mp (le_of_lt h0)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Diff.constant (h : Diff a b) (k : Still b) : b = 0 := by
  obtain ⟨f,g,_,hg,p⟩ := h
  rw [← hg,cl_zero]
  refine small_of_event fun ε he => ?_
  filter_upwards [p,k g hg ε he] with n hn kk t ht
  obtain ⟨r,hr,e⟩ := mvt hn.2 times_left times_right period_pos.le
  rw [hn.1,sub_self,sub_zero] at e
  have hz := (mul_eq_zero.mp e.symm).resolve_right period_pos.ne'
  simpa only [hz,sub_zero] using kk t ht r hr

theorem Diff.still_square (h : Diff a (b*b)) : Still a := by
  obtain ⟨f,g,hf,hg,p⟩ := h
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective b
  change cl z = b at hz
  have s := (cl_eq g (z*z)).mp (by rw [map_mul,hz,hg])
  apply still_of f hf
  intro ε he
  have hp := div_pos he period_pos
  filter_upwards [p,s.event hp] with n hn hs t ht
  have le (u v : ℝ) (hu : u ∈ times) (hv : v ∈ times) (l : u ≤ v) :
      -ε ≤ f.val (n,v) - f.val (n,u) := by
    obtain ⟨r,hr,e⟩ := mvt hn.2 hu hv l
    have a : |g.val (n,r) - z.val (n,r) * z.val (n,r)| ≤ ε/period :=
      hs r (Icc_subset_Icc hu.1 hv.2 hr)
    have q : -(ε/period) ≤ g.val (n,r) := by linarith [(abs_le.mp a).1,sq_nonneg (z.val (n,r))]
    rw [e]
    have r1 := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr l)
    have r2 := mul_le_mul_of_nonneg_left (show v-u ≤ period by linarith [hu.1,hv.2]) hp.le
    rw [div_mul_cancel₀ _ period_pos.ne'] at r2
    linarith
  exact abs_le.mpr ⟨le _ _ times_left ht ht.1,by linarith [le _ _ ht times_right ht.2,hn.1]⟩

theorem Diff.still (h : Diff a 0) : Still a :=
  (show Diff a (0*0) by simpa using h).still_square

theorem Diff.fixed (h : Diff a 0) (k : Start a) : a = 0 := h.still.zero k

theorem Diff.oscillator (h : Diff a b) (k : Diff b (-a)) (ha : Start a) (hb : Start b) :
    a = 0 ∧ b = 0 := by
  have e : Diff (a*a+b*b) 0 := by
    convert h.sq.add k.sq using 1
    ring
  exact no_squares (e.fixed (ha.sq.add hb.sq))

end

end QS.CoreZero.Cylinder
