module

public import QS.Proofs.AlgFastRowsVanishing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Use the log square and then the first derivative of the fourth
coefficient. The value of the undifferentiated fourth coefficient
is immaterial. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F}


theorem n2 (h : Tests w) (hc : n2Test = true) (hz : Vanish w s0) (hk : Vanish w s2) :
    point w 49 - 2*point w 1^2 - point w 6^2 = 0 := by
  have he := minus_multiple (at_row (h.two (hz 2 (by decide))))
    (at_row (h.radial 2 (by decide))) g2
  have hv := subst_energy (r2 h hz).2 (killed hk he)
  have hg := read_zero hv (minus_val (minus_val (var _ 49)
    (scaled_val 2 (var _ 1).square)) (var _ 6).square) hc (by decide)
  simpa only [Int.cast_ofNat] using hg

theorem deriv1_ok {ks : List ℕ} {i : ℕ} {q : Packed} (ho : (deriv1 ks i q).ok = true) :
    (pick i q).ok = true := by
  have hh : (dot (kill ks (atRow i q))).ok = true := ho
  simp only [dot,differentiate,Bool.and_eq_true] at hh
  exact substs_ok (p := pick i q) (cs := [(0,const 1)]) hh.1.1

theorem n4 {ks : List ℕ} (h : Tests w) (hz : Vanish w s0) (hk : Vanish w ks) :
    Gives (point w) (deriv1 ks 4 nr) 0 := by
  have he := h.four (hz 2 (by decide)) (u2 h hz) (r2 h hz).1
  have hg : Gives (point w) (pick 4 nr) (val (point w) (pick 4 nr)) := fun _ => rfl
  intro ho
  have ha := killed hk (dotted (killed hk (at_row hg))) ho
  exact ha.trans (he (deriv1_ok ho))

theorem no_pressure (h : Tests w) (hc : n4Square = true) (hz : Vanish w s0)
    (hk : Vanish w s4) : point w 49 = 0 := by
  have he := killed hk (dot_zero (n4 h hz hk))
  have hg := minus_multiple he (d2 hk (h.radial 4 (by decide))) g4
  exact sq_eq_zero_iff.mp (read_zero hg (var (point w) 49).square hc (by decide))

def offset (w : Frame p s F) := 3 * point w 35 - point w 3 * point w 37

theorem product (h : Tests w) (hc : n4Once = true) (hz : Vanish w s0)
    (hk : Vanish w s5) : (point w 4 + offset w)*point w 53 = 0 := by
  have he := minus_multiple (n4 h hz hk) (d1 hk (h.radial 4 (by decide))) g4
  have hf := minus_val ((var (point w) 4).add (scaled_val 3 (var _ 35)))
    ((var _ 3).mul (var _ 37))
  have hg := read_zero he (hf.mul (var _ 53)) hc (by decide)
  simpa only [offset,Int.cast_ofNat,add_sub_assoc] using hg

theorem transverse {J : Set ℝ} (hc : Chart p J s) (w : Frame p s F) : point w 6 ≠ 0 :=
  (map_ne_zero (algebraMap ℂ F)).mpr (Complex.ofReal_ne_zero.mpr hc.regular.transverse)

theorem square_scalar {a : F} (h : Scalar (a^2)) : Scalar a := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  rw [← hz,map_pow] at hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with he|he
  · exact ⟨z,he⟩
  · exact ⟨-z,by rw [map_neg,he,neg_neg]⟩

structure LowData (w : Frame p s F) : Prop where
  speed : w.V.coeff 1 = 0
  energy : w.X.coeff 2 = -en w
  vanish : Vanish w s5
  tilt : Scalar (point w 1)
  ne : point w 1 ≠ 0
  square : 2*point w 1^2 + point w 6^2 = 0
  prod : (point w 4 + offset w)*point w 53 = 0

theorem low_data {J : Set ℝ} (hc : Chart p J s) (h : Tests w) (hv : verified = true) :
    LowData w := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  simp only [verified,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨h₁,h₂⟩,h₄⟩,h₅⟩ := hv
  have hB := first h h₁
  have hz : Vanish w s0 := by
    intro i hi
    simp only [s0,List.mem_singleton] at hi
    subst i
    exact hB
  have hk := vanish2 h (vanish1 h hz)
  have hg := vanish3 h hk
  have hl := vanish4 h hg
  have hp := no_pressure h h₄ hz hl
  have hm := vanish5 h hk hg hl hp
  have hn := transverse hc w
  have hq : 2*point w 1^2 + point w 6^2 = 0 := by
    have he := n2 h h₂ hz hk
    rw [hp] at he
    linear_combination -he
  refine ⟨hB,(r2 h hz).2,hm,?_,?_,hq,product h h₅ hz hm⟩
  · apply square_scalar
    refine ⟨-((p.profiles.n:ℂ)^2)/2,?_⟩
    rw [map_div₀,map_neg,map_pow,map_ofNat]
    change -(point w 6^2)/2 = _
    linear_combination -hq/2
  · intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hq
    exact pow_ne_zero 2 hn hq

end

end QS.ParticularAlg.Fast.Rows.Code.Low
