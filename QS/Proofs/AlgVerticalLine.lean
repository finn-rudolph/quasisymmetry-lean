module

public import QS.Proofs.AlgFastConicPatch
import QS.Lib.AlgVerticalLine
import Mathlib.Tactic.Ring

/-! The radial patch controls every scaled derivative of its generators. Reduce the actual
equations at the first normal order and apply the common moving-line exclusion. -/

public section

namespace QS.Conic20

open ActiveClock ActiveClock.Polar IndependentClock IndependentClock.Shell
  IndependentClock.Jets MomentField

variable {K : Type*} [Field K] [CharZero K] {o : K → ℚ} {D : Derivation ℤ K K}
  {x : ℕ → K} {e : K}

private theorem exclude (ho : IsOrder o) (orbit : Orbit20 x D)
    (hc : ∀ a : ℤ, (a:K) ≠ 0 → o (a:K) = 0)
    (he : e ∈ controlled ho (e • D)) (hd : D e ∈ controlled ho (e • D))
    (hm : Contains (controlled ho (e • D)) (point e x) quad)
    (hg : x 5^2+x 12^2 ≠ 0) (pole : o (x 5^2+x 12^2) = -1)
    (hz : Higher o (x 43) 0) (ha : point e x 40 = 1)
    (hx : Higher o (point e x 4) 0) (hp : Higher o (point e x 5) 0)
    (ht : Higher o (point e x 12) 0)
    (hb : ¬ Higher o (point e x 42+2*point e x 41) 0) : False := by
  let Δ := e • D
  let R := controlled ho Δ
  have hn : e ≠ 0 := left_ne_zero_of_mul_eq_one (by
    simpa only [point,show order 40 = 1 by decide,pow_one] using ha : e*x 40 = 1)
  have norm : point e x 5^2+point e x 12^2 = e^2*(x 5^2+x 12^2) := by
    simp only [point,show order 5 = 1 by decide,show order 12 = 1 by decide,pow_one]
    ring
  have hQ : 2*point e x 1^2*point e x 2*point e x 12+
      (-point e x 1^4*point e x 2^2+point e x 2^2)*e ∈ R := by
    have h₁ := hm 1 (by decide)
    have h₂ := hm 2 (by decide)
    have h₃ := hm 12 (by decide)
    repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.neg_mem |
      apply ofNat_mem | apply pow_mem
  obtain ⟨r,hr,he',l₁,l₂,l₃,hmin⟩ :=
    Vertical.first_level ho hn hg pole norm hx hp ht (hm 4 (by decide)) hd
      (hm 41 (by decide)) hQ rfl
      (by change e*D _ = _;rw [speed_eq,orbit.speed_x,show order 4 = 1 by decide,Nat.cast_one];ring)
      (by change e*D _ = _;rw [speed_eq,orbit.speed_p,ha,show order 5 = 1 by decide,Nat.cast_one];ring)
      (by change e*D _ = _;rw [speed_eq,orbit.speed_y,ha,show order 12 = 1 by decide,Nat.cast_one];ring)
  let z : R := ⟨e,he⟩
  let m : R := ⟨D e,hd⟩
  obtain ⟨y,l⟩ := lift_of (e := z) hm
  obtain ⟨δ,hδ⟩ := cut_deriv ho Δ r
  let φ := cut ho Δ r
  have vz : Vanish Δ o (y 43).val := by
    rw [l 43 (by decide),point,show order 43 = 0 by decide,pow_zero,one_mul]
    exact vanish_of_eigen ho hz (orbit.speed_z e)
      (R.mul_mem (R.neg_mem (ofNat_mem R 2)) (hm 40 (by decide)))
  have lx : Level Δ o r (y 4).val := (l 4 (by decide)).symm ▸ l₁
  have lp : Level Δ o r (y 5).val := (l 5 (by decide)).symm ▸ l₂
  have lt : Level Δ o r (y 12).val := (l 12 (by decide)).symm ▸ l₃
  have hk : Kill φ z y := ⟨(cut_zero ho Δ r z).mpr he',cut_product ho Δ r _ _ vz lx,
    cut_product ho Δ r _ _ vz lp,cut_product ho Δ r _ _ vz lt⟩
  have proj : Conic20.Project D z x y φ δ m := by
    refine ⟨orbit,l,hk,cut_numeric ho Δ r hc,rfl,?_⟩
    intro a b hab
    exact (hδ a).trans (congrArg φ (Subtype.ext hab))
  have va : y 40 = 1 := Subtype.ext ((l 40 (by decide)).trans ha)
  have vb : ¬ Higher o ((y 42).val+2*(y 41).val) 0 := by
    rw [l 42 (by decide),l 41 (by decide)]
    exact hb
  have h := Vertical.gain proj.system proj.num hr va vb lx lp lt
  rw [l 4 (by decide),l 5 (by decide),l 12 (by decide)] at h
  exact hmin h

open ParticularAlg ParticularAlg.Fast.Branch Pressure

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
  {v : Place (polar h).k (polar h).G}

private theorem Patch.control {e' : Germ} (q : Patch h v e') :
    let R := controlled v.order (e' • laurentD.intDeriv)
    e' ∈ R ∧ laurentD.intDeriv e' ∈ R ∧ Contains R (Shell.point e' (state h)) quad := by
  obtain ⟨_,_,hm,hd,hs⟩ := q.prepared
  have sub : (algebra h e').toSubring ≤ controlled v.order (e' • laurentD.intDeriv) := by
    intro z hz i
    apply (v.V.valuation_le_one_iff _).mp
    apply q.bounded_all
    induction i with
    | zero => exact hz
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hh := hs _ ih
      rw [rate_apply] at hh
      exact hh
  exact ⟨sub (Algebra.subset_adjoin (Or.inl rfl)),sub hd,fun i hi => sub (hm i hi)⟩

private theorem radial_patch (g : ParticularAlg.Fast.Branch.Vertical (polar h) v (polar h).α) :
    Patch h v (polar h).α⁻¹ := by
  let e := (polar h).α⁻¹
  have ha : e*state h 40 = 1 := inv_mul_cancel₀ g.nonzero
  refine ⟨g.pole,⟨40,by decide,ha⟩,on_rates (fun _ hi => v.bounded (slow_base h hi))
    (guard_small h v).bounded ?_ ?_⟩
  · intro i hi
    rw [← div_eq_inv_mul]
    simp only [Slice.weights,List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact g.x.bounded
    · exact g.p.bounded
    · exact g.t.bounded
    · exact g.a
    exact g.b
  rw [inv_pow,← div_eq_inv_mul]
  exact g.s

/-- The nonzero residue of the ratio velocity suffices. No choice
of square root of −1 or classification of projective faces is needed. -/
theorem moving_vertical (g : ParticularAlg.Fast.Branch.Vertical (polar h) v (polar h).α)
    (hb : ¬ v.Small (LaurentSeries.derivative ℂ (polar h).β/(polar h).α^2+
      2*((polar h).β/(polar h).α))) : False := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  obtain ⟨he,hd,hm⟩ := (radial_patch g).control
  have hc : ∀ a : ℤ, (a:Germ) ≠ 0 → v.o (a:Germ) = 0 :=
    fun a => v.trivial _ (intCast_mem _ a)
  refine exclude v.order (orbit h) hc he hd hm (by rw [state_norm];exact (polar h).hg)
    (by rw [state_norm];exact v.pole) (guard_small h v) ?_ ?_ ?_ ?_ ?_
  · rw [Shell.point,show order 40 = 1 by decide,pow_one]; exact inv_mul_cancel₀ g.nonzero
  · rw [Shell.point,show order 4 = 1 by decide,pow_one,← div_eq_inv_mul]; exact g.x
  · rw [Shell.point,show order 5 = 1 by decide,pow_one,← div_eq_inv_mul]; exact g.p
  · rw [Shell.point,show order 12 = 1 by decide,pow_one,← div_eq_inv_mul]; exact g.t
  rw [Shell.point,Shell.point,show order 41 = 1 by decide,show order 42 = 2 by decide,
    pow_one,inv_pow,← div_eq_inv_mul,← div_eq_inv_mul]
  exact hb

theorem nonfixed {k G s b : Germ} {v : Place k G} {j : ℂ}
    (hs : v.At s (2*j)) (hb : ¬ v.At b (-j)) : ¬ v.Small (s+2*b) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  intro h
  apply hb
  unfold Place.At at hs ⊢
  rw [map_mul,map_ofNat] at hs
  rw [map_neg,show b- -algebraMap ℂ Germ j =
      (2:Germ)⁻¹*((s+2*b)-(s-2*algebraMap ℂ Germ j)) by ring]
  exact (h.sub hs).times _ (inv_mem (ofNat_mem _ _))

end QS.Conic20
