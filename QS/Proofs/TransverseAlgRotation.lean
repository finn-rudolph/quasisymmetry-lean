module

public import QS.Proofs.TransverseAlgPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Recover the real linear coefficients and the bounded scaled angular variable from the Q row. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc QS.RankMixed.MixedArc Tilt

def A (z : Jet F) := (d z-3)*z.K^2/4
def B (z : Jet F) (H : ℝ) := z.K*line z (algebraMap ℝ F H)
def rem (z : Jet F) :=
  let i := algebraMap ℝ F z.c.I
  2*z.G*z.r + (d z-2-8*i*z.G)/4 + (i-algebraMap ℝ F z.c.P/2)*z.K

variable {z : Jet F} {v : QS.MixedArc.Place F} {J j : F} {H : ℝ} {m : ℚ}

theorem mem_rem (h : Flow z) (he : offset z = algebraMap ℝ F H) : rem z ∈ unitBase J z.K := by
  have g := memG (J := J) he
  have k := memK (z := z) (J := J)
  have r := memr (J := J) h
  have d' : d z ∈ unitBase J z.K := sub_mem (ofNat_mem _ 2) ((unitBase J z.K).algebraMap_mem _)
  unfold rem
  dsimp only
  repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem |
    apply div_mem | apply ofNat_mem | apply IntermediateField.algebraMap_mem

theorem split (h : Correct z) (ho : z.D (offset z) = 0) (he : offset z = algebraMap ℝ F H) :
    area z = A z*z.X^2 + B z H*z.X +
      (((algebraMap ℝ F z.c.I)^2-3*z.G-d z*z.K)*z.T - algebraMap ℝ F z.c.j*z.p)
      + rem z := by
  have q := forced h ho he
  unfold A B rem
  unfold low at q
  dsimp only at q ⊢
  linear_combination z.K/4*q +
    ((algebraMap ℝ F z.c.I^2-3*z.G)*z.T-algebraMap ℝ F z.c.j*z.p
      + 2*z.G*z.r + (d z-2-8*algebraMap ℝ F z.c.I*z.G)/4 - area z) * h.unit

namespace SignedPole

variable (h : SignedPole v z J H m j)
include h

theorem mem_d : d z ∈ unitBase J z.K := (units h.pair h.norm).2

theorem mem_A : A z ∈ unitBase J z.K :=
  div_mem (mul_mem (sub_mem h.mem_d (ofNat_mem _ 3)) (pow_mem memK _)) (ofNat_mem _ 4)

theorem mem_rem : rem z ∈ unitBase J z.K := Joint.mem_rem h.state.toFlow h.norm

theorem mem_spin : spin z ∈ unitBase J z.K := by
  have g := memG (J := J) h.norm
  have k := memK (z := z) (J := J)
  have d' := h.mem_d
  unfold spin
  repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem |
    apply neg_mem | apply div_mem | apply ofNat_mem | apply one_mem

theorem mem_aux : aux z ∈ unitBase J z.K :=
  mul_mem (sub_mem (div_mem (ofNat_mem _ 3) (ofNat_mem _ 4)) h.mem_d) memK

theorem split :
    area z = A z*z.X^2 + B z H*z.X +
      (((algebraMap ℝ F z.c.I)^2-3*z.G-d z*z.K)*z.T - algebraMap ℝ F z.c.j*z.p)
      + rem z :=
  Joint.split h.state h.fixed h.norm

theorem line_bound (hs : v.Bound (area z) (-m)) : v.Small (B z H) (-m) := by
  have l := h.lt
  have a : v.Small (A z*z.X^2) (-m-1) :=
    ((h.reg h.mem_A).mul (h.pair.pole.bound.pow 2)).small (by norm_num; linarith)
  have b : v.Bound ((algebraMap ℝ F z.c.I)^2-3*z.G-d z*z.K) 0 := by
    apply h.reg
    exact sub_mem (sub_mem (pow_mem ((unitBase J z.K).algebraMap_mem _) _)
      (mul_mem (ofNat_mem _ 3) (memG h.norm))) (mul_mem h.mem_d memK)
  have f := (b.mul h.big.bound).sub ((v.real z.c.j).mul h.pole.bound)
  have e := ((((hs.small (by linarith : -m-1 < -m)).sub a).sub
    (f.small (by linarith))).sub ((h.reg h.mem_rem).small (by linarith))).div h.pair.pole
  rw [show area z - A z*z.X^2 -
      (((algebraMap ℝ F z.c.I)^2-3*z.G-d z*z.K)*z.T - algebraMap ℝ F z.c.j*z.p)
      - rem z = B z H*z.X by linear_combination h.split,
    mul_div_cancel_right₀ _ h.pair.pole.ne] at e
  exact e.mono (by linarith)

theorem real (hs : v.Bound (area z) (-m)) : z.c.I^2 = H ∧ z.c.j = 0 := by
  let i := algebraMap ℝ F (z.c.I^2-H)
  let b := algebraMap ℝ F z.c.j
  have l := h.line_bound hs
  have r : v.Small (line z (algebraMap ℝ F H)) (-m) := by
    have a := l.div h.k
    rw [B,mul_div_cancel_left₀ _ h.k.ne] at a
    exact a.mono (by linarith)
  have g : v.Small ((i-b*j)*z.p) (-m) := by
    have b' : v.Bound b 0 := v.real z.c.j
    have q := r.sub ((b'.mul h.temp).small (by linarith [h.lt]))
    convert q using 1
    simp only [i,b,line,map_sub,map_pow]
    ring
  have t : i-b*j = 0 := by
    by_contra n
    have w := h.unit (sub_mem ((unitBase J z.K).algebraMap_mem (z.c.I^2-H))
      (mul_mem ((unitBase J z.K).algebraMap_mem z.c.j) h.mem)) n
    have a : v.Exact ((i-b*j)*z.p) (-m) := by simpa only [zero_add] using w.mul h.pole
    exact a.absurd g
  have e : i^2+b^2 = 0 := by
    rw [sub_eq_zero.mp t,mul_pow,h.signed]
    ring
  have s := (algebraMap ℝ F).injective
    (show algebraMap ℝ F ((z.c.I^2-H)^2+z.c.j^2) = algebraMap ℝ F 0 by
      rw [map_add,map_pow,map_pow,map_zero]; exact e)
  obtain ⟨p,q⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp s
  exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp p),
    (pow_eq_zero_iff two_ne_zero).mp q⟩

theorem eq (hs : v.Bound (area z) (-m)) :
    area z = A z*z.X^2 + spin z*z.T + rem z := by
  obtain ⟨i,b⟩ := h.real hs
  rw [h.split,B,line,← map_pow,i,b,map_zero]
  rw [← h.norm,offset,spin]
  ring

theorem zed (hs : v.Bound (area z) (-m)) : v.Bound (A z*z.X^2) (-m) := by
  rw [show A z*z.X^2 = area z - spin z*z.T - rem z by linear_combination -h.eq hs]
  exact (hs.sub (((h.reg h.mem_spin).mul h.big.bound).mono (by linarith))).sub
    ((h.reg h.mem_rem).mono (by linarith [h.lt]))

theorem angle_bound (hs : v.Bound (area z) (-m)) : v.Bound (angle z j) 0 := by
  have e := ((h.j_unit.neg.bound.mul (h.zed hs)).div h.k).div h.pole
  rw [show -j*(A z*z.X^2)/z.K/z.p = angle z j by
    unfold A angle
    field_simp [h.k.ne,h.pole.ne]] at e
  exact e.mono (by linarith)

theorem ax (hs : v.Bound (area z) (-m)) : Lead h.scale 1 (A z*z.X^2) (j*angle z j*z.K) := by
  have k : z.p*(j*angle z j*z.K) = A z*z.X^2 := by
    unfold A angle
    field_simp [h.pole.ne]
    linear_combination -(d z-3)*z.K^2*z.X^2*h.signed
  constructor
  · rw [← mul_div_cancel_left₀ (j*angle z j*z.K) h.pole.ne,k]
    exact ((h.zed hs).div h.pole).mono (by linarith)
  · change v.Bound (A z*z.X^2-z.p^1*(j*angle z j*z.K)) _
    rw [pow_one,k,sub_self]
    exact v.zero _

theorem chart (hs : v.Bound (area z) (-m)) :
    Chart h.scale z 1 (-j) (-z.K/4) (rot z j (angle z j)) := by
  refine ⟨h.pair.pole,h.k,h.r,h.g,h.p,h.t,h.radial_lead,?_⟩
  refine (((h.ax hs).add ((Lead.same h.scale (h.reg h.mem_spin)).mul h.t)).add
    (Lead.same h.scale (h.reg h.mem_rem)).lift).replace (h.eq hs).symm ?_
  unfold rot
  ring

end SignedPole

end Joint

end

end QS.RankTransverse.V
