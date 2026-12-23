module

public import QS.Proofs.TransverseAlgCubic
public import QS.Proofs.TransverseAlgDominant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The signed component pole after the norm is forced. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc QS.RankMixed.MixedArc Tilt

variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F} {m : ℚ} {H : ℝ}

def ratio (z : Jet F) := 4*z.G / z.K
def angle (z : Jet F) (j : F) := -j*(d z-3)*z.K*z.X^2/(4*z.p)

theorem ratio_step (h : Flow z) (hk : z.D z.K ≠ 0)
    (he : offset z = algebraMap ℝ F H) :
    z.euler (ratio z) = -2*(ratio z+1) := by
  have nk := left_ne_zero_of_mul_eq_one h.unit
  have e : ratio z = 4*algebraMap ℝ F H/z.K-1 := by
    rw [ratio,← he,offset]
    field_simp
    ring
  rw [e,h.euler.sub,h.euler.one,h.euler.div nk,h.euler.mul,h.euler.ofNat,
    h.euler.const,h.eulerK hk]
  field_simp
  ring

theorem ratio_move (h : Flow z) (hk : z.D z.K ≠ 0)
    (he : offset z = algebraMap ℝ F H) (hn : offset z ≠ 0) :
    z.euler (ratio z) ≠ 0 := by
  rw [ratio_step h hk he]
  apply mul_ne_zero (by norm_num)
  intro e
  have nk := left_ne_zero_of_mul_eq_one h.unit
  rw [ratio] at e
  apply hn
  unfold offset
  field_simp at e
  linear_combination e/4

theorem units (q : PairPlace v J z.K z.X)
    (he : offset z = algebraMap ℝ F H) :
    ratio z ∈ unitBase J z.K ∧ d z ∈ unitBase J z.K :=
  ⟨div_mem (mul_mem (ofNat_mem _ 4) (memG he)) memK,
    sub_mem (ofNat_mem _ 2) ((unitBase J z.K).algebraMap_mem _)⟩

theorem width (h : Flow z) (q : PairPlace v J z.K z.X) {j : F} (hj : j^2 = -1)
    (mj : j ∈ unitBase J z.K) (hp : v.Exact z.p (-m)) (hd : d z ≠ 3) :
    v.Exact (angle z j) (m-2) := by
  have nj : j ≠ 0 := by intro e; simp [e] at hj
  have md : d z-3 ∈ unitBase J z.K :=
    sub_mem (sub_mem (ofNat_mem _ 2) ((unitBase J z.K).algebraMap_mem _)) (ofNat_mem _ 3)
  have a : v.Exact j 0 := ⟨nj,q.unit _ mj nj⟩
  have b : v.Exact (d z-3) 0 := ⟨sub_ne_zero.mpr hd,q.unit _ md (sub_ne_zero.mpr hd)⟩
  have c : v.Exact z.K 0 := ⟨left_ne_zero_of_mul_eq_one h.unit,
    q.unit _ memK (left_ne_zero_of_mul_eq_one h.unit)⟩
  have e := (((a.neg.mul b).mul c).mul (q.pole.pow 2)).div ((v.num 4).mul hp)
  rw [show (0:ℚ)+0+0+↑(2:ℕ)*(-1)-(0+ -m) = m-2 by ring] at e
  exact e

theorem assemble (h : Correct z) (hk : z.D z.K ≠ 0) (he : offset z = algebraMap ℝ F H)
    (hn : offset z ≠ 0) (q : PairPlace v J z.K z.X) (dv : v.D = z.euler)
    (lt : 1 < m) {u : F} (wt : d z = 3 ∨ v.Exact u (m-2))
    (bd : v.Bound u 0) (cmp : v.Bound (test (ratio z) (d z) u) (m-1)) :
    Front v m (ratio z) (d z) u := by
  have lift {a : F} (ma : a ∈ unitBase J z.K) (na : a ≠ 0) : v.Exact a 0 :=
    ⟨na,q.unit _ ma na⟩
  obtain ⟨ma,md⟩ := units q he
  have da : v.D (ratio z) = -2*(ratio z+1) := by rw [dv,ratio_step h.toFlow hk he]
  have na : v.D (ratio z) ≠ 0 := by rw [dv]; exact ratio_move h.toFlow hk he hn
  have dd : v.D (d z) = 0 := by rw [d,v.hd.sub,v.hd.ofNat,v.hd.const,sub_zero]
  refine ⟨lt,lift ma (div_ne_zero (mul_ne_zero (by norm_num) h.spin)
    (left_ne_zero_of_mul_eq_one h.unit)),da,lift ?_ na,dd,lift ?_ (lin_ne v.hd na dd),
    ?_,?_,wt,bd,cmp⟩
  · rw [da]
    exact mul_mem (neg_mem (ofNat_mem _ 2)) (add_mem ma (one_mem _))
  · unfold lin
    repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem |
      apply ofNat_mem | apply one_mem
  · have b : quad (ratio z) (d z) ∈ unitBase J z.K := by
      unfold quad
      repeat' first | assumption | apply sub_mem | apply mul_mem | apply ofNat_mem | apply one_mem
    by_cases n : quad (ratio z) (d z) = 0
    · exact Or.inl n
    exact (lift b n).bound
  · intro s
    by_contra n
    refine (lift ?_ n).absurd s
    unfold fixed
    repeat' first | assumption | apply sub_mem | apply mul_mem | apply ofNat_mem | apply one_mem

theorem rate (h : Flow z) (hk : z.D z.K ≠ 0) (q : PairPlace v J z.K z.X)
    (dv : v.D = z.euler) (lt : 1 < m) (hp : v.Exact z.p (-m)) (ht : v.Bound z.T (-m)) :
    ∀ {a : F} {n : ℚ}, a ∈ field z J → v.Bound a n → v.Bound (z.euler a) n := by
  have k : v.Exact z.K 0 := ⟨left_ne_zero_of_mul_eq_one h.unit,
    q.unit _ memK (left_ne_zero_of_mul_eq_one h.unit)⟩
  have r : v.Exact z.r 0 := ⟨right_ne_zero_of_mul_eq_one h.unit,
    q.unit _ (memr h) (right_ne_zero_of_mul_eq_one h.unit)⟩
  have l := hp.sub (q.pole.bound.small (by linarith : -m < -1))
  have ex : v.Bound (z.euler z.X/z.X) 0 := by
    rw [Jet.euler,h.dX]
    have a := ((v.num 2).bound.mul r.bound).mul ht
    have b : v.Bound (z.X^2+2*z.r*z.T-z.r^2) (-m-1) :=
      (((q.pole.bound.pow 2).mono (by norm_num; linarith)).add (a.mono (by linarith))).sub
        ((r.bound.pow 2).mono (by norm_num; linarith))
    exact ((b.div l).div q.pole).mono (by linarith)
  have dk : v.Bound (v.D z.K) 0 := by
    rw [dv,h.eulerK hk]
    exact ((v.num 2).bound.mul k.bound).mono (by norm_num)
  have eq : v.D z.X = (z.euler z.X/z.X)*z.X := by rw [dv,div_mul_cancel₀ _ q.pole.ne]
  intro a n ma ha
  rw [← dv]
  simpa only [add_zero] using q.rate (in_closure.mp ma) eq dk ex ha


/-- The inputs of the joint-pole comparison are two congruences from
Q, C and the Riccati equation after scaling by powers of p. -/
structure Data (v : QS.MixedArc.Place F) (z : Jet F) (J : F) (m : ℚ) : Prop where
  temp : v.Bound z.T (-m)
  contact : ∃ j : F, j^2 = -1 ∧ j ∈ unitBase J z.K ∧
    v.Bound (angle z j) 0 ∧
    v.Bound (test (ratio z) (d z) (angle z j)) (m-1) ∧
    (v.Exact (angle z j) 0 →
      v.Small (ratio z * z.euler (angle z j) -
        4*angle z j*(ratio z + d z + angle z j)) 0)

theorem Data.excludes (h : Correct z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (he : offset z = algebraMap ℝ F H) (hn : offset z ≠ 0)
    (q : PairPlace v J z.K z.X) (dv : v.D = z.euler)
    (branch : z.p ∈ field z J ∨ v.Exact z.p (-3))
    (lt : 1 < m) (hp : v.Exact z.p (-m)) (s : Data v z J m) : False := by
  obtain ⟨j,nj,mj,b,f,e⟩ := s.contact
  have wt : d z = 3 ∨ v.Exact (angle z j) (m-2) :=
    or_iff_not_imp_left.mpr (width h.toFlow q nj mj hp)
  have t := assemble h hk he hn q dv lt wt b f
  rcases b.cases with small|tie
  · exact t.small small
  have p : z.p ∈ field z J := by
    rcases branch with p|p
    · exact p
    rcases wt with d3|w
    · apply False.elim
      exact tie.ne (by rw [angle,d3]; ring)
    linarith [tie.eq w,p.eq hp]
  have mt := memT he p
  let P : QS.MixedArc.Germ F :=
    ⟨v,field z J,z.euler,h.euler,field_closed h.toFlow hk hj p mt,
      rate h.toFlow hk q dv lt hp s.temp⟩
  obtain ⟨ma,md⟩ := units q he
  have mu : angle z j ∈ field z J := div_mem
    (mul_mem (mul_mem (mul_mem (neg_mem (Tilt.sub mj))
      (sub_mem (Tilt.sub md) (ofNat_mem _ 3))) (Tilt.sub memK)) (pow_mem memX _))
    (mul_mem (ofNat_mem _ 4) p)
  refine t.tie P rfl dv.symm ⟨Tilt.sub ma,t.ad.bound⟩
    ⟨Tilt.sub md,((v.num 2).bound.sub (v.real _))⟩ ⟨mu,b⟩ ?_
  rw [dv]
  exact e tie

end Joint

end

end QS.RankTransverse.V
