module

public import QS.Proofs.AlgSignedLimitRaw
import Mathlib.Tactic.Ring

/-! Produce the one-variable system. When the projected scale
a-b vanishes, only its products with the Euler derivatives enter
the homogeneous equations, so no division by a-b is used there. -/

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

theorem profile_const (c : ℕ → ℂ) : ∃ d : ℂ, prof R c = algebraMap ℂ R d := by
  refine ⟨2 - 4*c 25 + 2*c 27 - c 37,?_⟩
  simp only [prof,map_sub,map_add,map_mul,map_ofNat]

theorem twist_const (c : ℕ → ℂ) (ht : t^2 = -1) : ∃ d : ℂ, twist c t = algebraMap ℂ R d := by
  have hi : (algebraMap ℂ R Complex.I)^2 = -1 := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
  have he : ∃ z : ℂ, t = algebraMap ℂ R z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hi.symm) with he | he
    · exact ⟨_,he⟩
    · exact ⟨-Complex.I,by rw [map_neg,he]⟩
  obtain ⟨z,rfl⟩ := he
  exact ⟨(c 35)^2+3*z*c 26,by simp only [twist,map_add,map_mul,map_ofNat,map_pow]⟩

include h s hr in
theorem extract_at (h₀ : c 19 = 0) (hp : Positive (normed k (norm p T)))
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) :
    ∃ E o d z, System K E o G a b v w d z := by
  obtain ⟨o,E,e⟩ := (embed_curve s.over s.hk h.hk).clock
  obtain ⟨d,hd⟩ := profile_const (R := R) c
  obtain ⟨c₀,hc⟩ := twist_const c (read_polar h s.hc s.ht)
  obtain ⟨hq,hx⟩ := speed_rows h s hr
  have hm := angular_magnetic h s hr h₀ hC hM
  have hv := Frame.vel_eq h s e
  rw [hd,hc] at hq
  rw [hc] at hx
  rw [hd,hc,hv] at hm
  have hh (hne : a ≠ b) : E G = u ∧ E (E G) = l := by
    obtain ⟨h₁,h₂⟩ := Frame.diff h s e
    have he := mul_left_cancel₀ (sub_ne_zero.mpr hne) h₁
    exact ⟨he,by rw [he];exact mul_left_cancel₀ (sub_ne_zero.mpr hne) h₂⟩
  refine ⟨E,o,d,c₀,e,Frame.gn h s,Frame.pos h s hp,⟨?_,?_⟩,?_,?_⟩
  · by_cases he : a = b
    · subst b
      have hw : w = a := by
        rcases hr with ⟨_,ha,_,ht⟩|⟨_,ha,hb,_,_⟩
        · rw [ha,q.δ.map_one_eq_zero,one_mul] at ht
          exact (sub_eq_zero.mp ht.symm).symm.trans ha.symm
        exact (zero_ne_one (ha.symm.trans hb)).elim
      rw [hw] at hq ⊢
      unfold Q pq sq normed direction
      unfold Q pq sq at hq
      convert hq using 1
      ring
    · obtain ⟨h₁,h₂⟩ := hh he
      rw [radial,accel,h₂,h₁]
      exact hq
  · by_cases he : a = b
    · subst b
      simpa only [normed,direction,sub_self,zero_mul] using hm
    rw [radial,(hh he).1]
    exact hm
  · intro he
    rw [(hh he).1]
    exact Frame.reg h s
  · rcases hr with ⟨_,ha,hv',hb⟩|⟨_,ha,hb,hv',_⟩
    · rw [hv] at hb
      refine .inl ⟨ha,hv',?_⟩
      rw [← ha]
      exact hb
    · have he : a ≠ b := by rw [ha,hb];exact zero_ne_one
      refine .inr ⟨ha,hb,hv',?_⟩
      rw [radial,accel,(hh he).2,(hh he).1]
      exact hx ha

include h in
theorem extract (h₀ : c 19 = 0) (hp : Positive (normed k (norm p T)))
    (hC : eval (initial c k n x p T) angularRow = 0)
    (hM : eval (initial c k n x p T) Mrow = 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (K : F), ∃ E o G a b v w d z,
      System K E o G a b v w d z := by
  obtain ⟨V,r,z,F,_,_,q,pl,ho,hc,mw,hr⟩ := first h
  obtain ⟨K,G,u,l,t,a,b,v,w,s,hs⟩ := get_frame h pl ho hc mw hr
  obtain ⟨E,o,d,z₀,he⟩ := extract_at h s hs h₀ hp hC hM
  exact ⟨F,_,_,K,E,o,G,a,b,v,w,d,z₀,he⟩


end

end QS.ParticularAlg.ConicEnd
