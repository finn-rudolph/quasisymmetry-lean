module

public import QS.Proofs.AlgSignedLimitFrame
public import QS.Proofs.AlgSignedLimitFormula
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Both charts, including the γ=0 branch, satisfy one homogeneous
system. At this stage h and j are still projections of EG/G and E²G/G. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed Local Cert Symbols Rows

variable {V : ValuationSubring Germ} {k n x p T U H r z : Germ}
  {c : ℕ → ℂ}
  (h : Data k n x p T (param c 35) (param c 26) (param c 37) (Tilt.profile c) (fprof c) U H)
  {R : Type} [Field R] [Algebra ℂ R]
  {q : Collapse (localA k n p T U z) V (relative r) R}
  {v w a b t G u l K : R}
  (s : Frame q x H K G u l t a b v w)
  (hr : (r=p ∧ a=1 ∧ v=w ∧ q.δ b = b*(b-w)) ∨
       (r=x ∧ a=0 ∧ b=1 ∧ v=1 ∧ gamma k (Tilt.profile c) U H = 0))

theorem prof_im (q : Collapse (localA k n p T U z) V (relative r) R) (c : ℕ → ℂ) :
    Image q (Tilt.profile c) (prof R c) :=
  ((((Image.num q 2).sub ((Image.num q 4).mul (Image.scalar q (c 25)))).add
    ((Image.num q 2).mul (Image.scalar q (c 27)))).sub (Image.scalar q (c 37)))

include h s hr

theorem speed_rows :
    Q a b w (u/G) (l/G) (G/K^2) (prof R c) (twist c t/K^2) = 0 ∧
    (a=0 → extra w (u/G) (l/G) (G/K^2) (twist c t/K^2)) := by
  have hk := Frame.kn h s
  have hg := Frame.gn h s
  have hm : Image q (gamma k (Tilt.profile c) U H) (4*l-2*u+prof R c*K^2) :=
    (((Image.num q 4).mul s.hl).sub ((Image.num q 2).mul s.hu)).add ((prof_im q c).mul (s.hk.pow 2))
  have hf {m : R} := read_speed (m := m) h s.hc s.ha s.hb s.ht s.hk s.hg s.hu s.hl
      (Image.scalar q (c 35)) (Image.scalar q (c 26)) s.hw
  rcases hr with ⟨hr,ha,_,_⟩ | ⟨hr,ha,hb,_,hγ⟩
  · subst r a
    have ht := hm.mul (s.hb.pow 2)
    rw [show gamma k (Tilt.profile c) U H*(x*p⁻¹)^2 =
      gamma k (Tilt.profile c) U H*x^2*p⁻¹*p⁻¹ by ring] at ht
    have hh := hf ht
    refine ⟨?_,fun e => (one_ne_zero e).elim⟩
    unfold Q pq sq twist
    field_simp
    linear_combination -hh
  · subst r a b
    have ht := hm.transfer (Image.zero q) hγ
    have hh := hf (m := 0) (by rw [hγ,zero_mul,zero_mul,zero_mul];exact Image.zero q)
    constructor
    · unfold Q pq sq
      field_simp
      linear_combination -ht
    · intro _
      unfold extra twist
      field_simp
      linear_combination hh

theorem angular_magnetic (h₀ : c 19 = 0)
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) :
    RowsAt a b (jets q.δ v w) (jets q.δ v ((a-b)*(u/G)-w)) (G/K^2) (prof R c) (twist c t/K^2) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have ht := read_polar h s.hc s.ht
  have ht₀ : t ≠ 0 := fun e => by simp [e] at ht
  have hk := Frame.kn h s
  have h₁ : 6*t*K^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ht₀) (pow_ne_zero _ hk)
  obtain ⟨ha,hz⟩ := slots h s.hw s.hv s.hc s.ha s.hb s.ht s.hg s.hu s.hk s.pl c
    (q.read (Local.baseIn h.hm))
  rcases hr with ⟨hr,ha',_,_⟩ | ⟨hr,ha',_,_,_⟩
  · subst r a
    have hc := normal_zero BandC.lifted_ok BandC.mul_ok BandC.regrouped_ok
      BandC.lower_fits BandC.regrouped_fits BandC.face_check s.hc h.pn ha hz hC
    have hm := normal_zero BandM.lifted_ok BandM.mul_ok BandM.regrouped_ok
      BandM.lower_fits BandM.regrouped_fits BandM.face_check s.hc h.pn ha hz hM
    rw [normal_c c K _ b t G _ _ hk ht] at hc
    rw [normal_m c K _ b t G _ _ hk ht h₀] at hm
    exact ⟨(mul_eq_zero.mp hc).resolve_left h₁,(mul_eq_zero.mp hm).resolve_left two_ne_zero⟩
  · subst r a
    have hc := huge_zero BandC.lifted_ok BandC.mul_ok BandC.regrouped_ok
      BandC.lower_fits BandC.regrouped_fits c_low c_reg c_check s.hc s.ha ha hz hC
    have hm := huge_zero BandM.lifted_ok BandM.mul_ok BandM.regrouped_ok
      BandM.lower_fits BandM.regrouped_fits BandM.lower_count BandM.regrouped_count
      BandM.corner_check s.hc s.ha ha hz hM
    rw [huge_c c K _ b t G _ _ hk] at hc
    rw [huge_m c K _ b t G _ _ hk ht] at hm
    exact ⟨(mul_eq_zero.mp hc).resolve_left h₁,(mul_eq_zero.mp hm).resolve_left two_ne_zero⟩


end

end QS.ParticularAlg.ConicEnd
