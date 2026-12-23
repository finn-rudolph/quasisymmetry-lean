module

public import QS.Lib.IndependentClockExclusionSmoothSymbol
public import QS.Lib.IndependentClockExclusionJetFaces
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Transport a first unbounded ordinary derivative through the
whole Q,C rows, retaining oscillators at every slot. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField Parameter Edge PressurePlace.Face Cert ParticularAlg RowLift

noncomputable section

theorem face_q : Fast.radial.checks (peak 4 jet_Q2_0) = true := by decide +kernel
theorem face_c : Fast.angular.checks (peak 5 jet_C_0) = true := by decide +kernel

variable {u : Site} {t : Parameter u} {n : ℕ} {s : ℚ} {x : Ser}
  {a : DualNumber Ser} {y : ℕ → DualNumber Ser}

theorem Probe.lower (h : u.Probe n s x a) (hv : u.Smooth n (u.P*t.z))
    (hs : s < 0) {j : ℕ} (hj : 0 < j) : u.Probe n s (x*t.z^j) 0 := by
  have hz := (Probe.fixed hs (t.smooth_z hv)).pow hs j
  have hh := h.mul hz hs
  have hb : Higher u.o (t.z^j) 0 := (t.zpos.pow u.ho hj).mono (by simp)
  let f : Ser →+* DualNumber Ser := TrivSqZeroExt.inlHom Ser Ser
  have ha : Higher u.o (nth (n+1) (x*t.z^j)-TrivSqZeroExt.snd (a*(f t.z)^j)) s := hh.app
  rw [← map_pow,DualNumber.snd_mul] at ha
  change Higher _ (_-(TrivSqZeroExt.fst a*0+TrivSqZeroExt.snd a*t.z^j)) _ at ha
  rw [mul_zero,zero_add] at ha
  refine ⟨hh.smooth,?_,hh.bound,?_⟩
  · rw [TrivSqZeroExt.fst_zero,sub_zero,mul_comm]
    exact raise hb h.smooth.bound
  rw [TrivSqZeroExt.snd_zero,sub_zero]
  have hc := ha.add u.ho (show Higher u.o (a.snd*t.z^j) s by rw [mul_comm]; exact improve hb h.size)
  rwa [sub_add_cancel] at hc

def Table (t : Parameter u) (n : ℕ) (s : ℚ) (y : ℕ → DualNumber Ser) :=
  ∀ i, u.Probe n s (u.jets i*t.z^point.w i) (y i)

theorem Table.monomial (h : Table t n s y) (hs : s < 0) (m : ℕ) :
    u.Probe n s (mono u.jets m*t.z^deg point.w m) (mono y m) := by
  have aux (j : ℕ) :
      u.Probe n s ((∏ i ∈ Finset.range j, u.jets i ^ digit m i)*t.z^(degN point.w m j))
        (∏ i ∈ Finset.range j, y i ^ digit m i) := by
    induction j with
    | zero => simpa [degN] using Probe.one u n hs
    | succ j ih =>
      rw [Finset.prod_range_succ,Finset.prod_range_succ,degN,zpow_add₀ t.nz,zpow_mul,zpow_natCast]
      convert ih.mul ((h j).pow hs (digit m j)) hs using 1
      ring
  have hf (i : ℕ) (hi : 19 ≤ i) : point.w i = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> omega
  rw [mono_eq_prod _ (le_max_left m 19),mono_eq_prod _ (le_max_left m 19),
    ← Weight.deg_large _ hf m (max m 19) (le_max_right m 19)]
  exact aux _

theorem Table.poly (h : Table t n s y) (hv : u.Smooth n (u.P*t.z)) (hs : s < 0)
    {p : CPoly} {d : ℤ} (hg : good point.w point.w d d p = true) :
    u.Probe n s (eval u.jets p*t.z^d) (eval y (peak d p)) := by
  induction p with
  | nil => simpa [peak,top,eval_nil] using Probe.zero u n hs
  | cons e p ih =>
    have ht : (deg point.w e.2 ≤ d ∧ deg point.w e.2 ≤ d) ∧ good point.w point.w d d p = true :=
      by simpa [good] using hg
    have hh := ih ht.2
    rw [eval_cons,add_mul]
    have he := (Probe.number u n hs e.1).mul (h.monomial hs e.2) hs
    rcases ht.1.1.eq_or_lt with hl|hl
    · rw [hl] at he
      rw [show peak d (e::p) = e::peak d p by simp [peak,top,hl],
        eval_cons,mul_assoc (e.1:Ser)]
      exact he.add hh
    rw [show peak d (e::p) = peak d p by simp [peak,top,hl.ne]]
    have hz := he.lower hv hs (j := (d-deg point.w e.2).toNat) (by omega)
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),mul_assoc,mul_assoc,← zpow_add₀ t.nz,
      add_sub_cancel,← mul_assoc (e.1:Ser)] at hz
    simpa only [zero_add] using hz.add hh

end
end QS.ClockExclusion.Site
