module

public import QS.Proofs.AlgStationTerms
import QS.Proofs.AlgFastBranchQuotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two stationary directions in the p chart of `ParticularAlgebraicity`.
Use the actual residual, including its 360 normalization. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Station

open Signed MomentField Cert RowLift LaurentSeries

noncomputable section

variable {w : Polar} {v : Place w.k w.G} {u : Signed w} {x a z t : ℂ}

theorem root (h : v.At (w.v^2) t) : ∃ z : ℂ, z^2 = t ∧ v.At w.v z := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
  unfold Place.At at h
  rw [← hz,map_pow,sq_sub_sq] at h
  rcases h.prime with hp|hm
  · exact ⟨-z,by rw [neg_sq,hz],by rw [Place.At,map_neg,sub_neg_eq_add]; exact hp⟩
  exact ⟨z,hz,hm⟩

/-- All jet orders, including the extra derivative needed for the
second part of Leading, stay regular after normalization. -/
theorem jets_mem (F : u.Regular) {b : Germ} (hb : w.c*b ∈ ringAt u) (i : ℕ) :
    w.c^(i+1)*(derivative ℂ)^[i] b ∈ ringAt u := by
  induction i with
  | zero => simpa using hb
  | succ i ih =>
    rw [Function.iterate_succ_apply',scale_diff u.hp]
    exact add_mem (closed F _ ih) (mul_mem (mul_mem (natCast_mem _ _)
      (by rw [rate u]; exact inside u u.rate₀.property)) ih)

section Inputs

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {v : Place (polar h).k (polar h).G} {u : Signed (polar h)}

theorem slots_mem (F : u.Regular) (i : ℕ) :
    (polar h).c^wt i * input d s i ∈ ringAt u := by
  have hp := jets_mem F (b := (polar h).p) (by rw [(polar h).cp u.hp]; exact one_mem _)
  have ht := jets_mem F (b := (polar h).T) (by rw [mul_comm]; exact inside u u.hv)
  have hs (b : ℂ) : (polar h).c^0 * (algebraMap ℂ (state d s) b).val ∈ ringAt u := by
    rw [pow_zero,one_mul]; exact (ringAt u).algebraMap_mem b
  unfold input Rows.Bridge.extended
  split
  · rename_i hi
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk,add_comm 44]
    exact hs _
  · match i with
    | 0 => rw [show wt 0 = 0 from rfl,pow_zero,one_mul]; exact curvature u
    | 1 => rw [show wt 1 = 0 from rfl,pow_zero,one_mul]; exact reciprocal u
    | 4 => rw [show wt 4 = 1 from rfl,pow_one,mul_comm]; exact inside u u.x₀.property
    | 5 => exact hp 0
    | 6 => exact hp 1
    | 7 => exact hp 2
    | 8 => exact hp 3
    | 9 => exact hp 4
    | 10 => exact hp 5
    | 12 => exact ht 0
    | 13 => exact ht 1
    | 14 => exact ht 2
    | 15 => exact ht 3
    | 16 => exact ht 4
    | 17 => exact ht 5
    | 23 | 24 => simp only [Rows.inputs,Subalgebra.coe_zero,mul_zero,zero_mem]
    | 2 | 3 | 11 | 18 | 19 | 20 | 21 | 22 | _+25 => exact hs _

theorem seeds (F : u.Regular) (f : FiniteFace (polar h) v)
    (g : Station (polar h) v x a t) (hz : v.At (polar h).v z) (r : Rates x a z) :
    Res (polar h).D v.V.valuation (polar h).x x ∧
    Res (polar h).D v.V.valuation (polar h).L a ∧
    Res (polar h).D v.V.valuation (polar h).v z := by
  have hx := residue F f g hz r (y := u.x₀) (b := x)
    (Ideal.subset_span (by simp [relations]))
  have ht := residue F f g hz r (y := u.t₀) (b := u.j*z)
    (Ideal.subset_span (by simp [relations]))
  refine ⟨hx,?_,?_⟩
  · rw [rate u]
    apply residue F f g hz r
    apply by_quotient (A := u.horizon)
    intro A _ _ π hv
    have e := images (π := π) (x := x) (a := a) (z := z) hv
    rw [sub_image,π.commutes,rate₀,sub_image,map_mul,e.hb,zero_mul,sub_zero,e.ha,sub_self]
  · have hn := (Res.const (D := (polar h).D) (v := v.V.valuation) (-u.j)).mul ht
    have hj : -u.j*(u.j*z) = z := by linear_combination -z*u.sq
    have he : -u.J*u.t = (polar h).v := by
      unfold Signed.t
      linear_combination -(polar h).v*u.sign
    rw [hj,map_neg] at hn
    rw [← he]
    exact hn

theorem slots_res {x a : ℚ} (hx : Res (polar h).D v.V.valuation (polar h).x (x:ℂ))
    (hr : Res (polar h).D v.V.valuation (polar h).L (a:ℂ))
    (hz : Res (polar h).D v.V.valuation (polar h).v z) (hp : (polar h).p ≠ 0)
    (i : ℕ) (hi : i ∈ columns) :
    Res (polar h).D v.V.valuation ((polar h).c^wt i * input d s i) (point x a z i) := by
  have P (n : ℕ) : Res (polar h).D v.V.valuation
      ((polar h).c^(n+1)*(derivative ℂ)^[n] (polar h).p)
      (((n.factorial:ℚ)*a^n:ℚ):ℂ) := by
    have hp₀ : Res (polar h).D v.V.valuation ((polar h).c*(polar h).p) 1 :=
      by rw [(polar h).cp hp]; exact Res.one
    simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,mul_one] using jets hp hr hp₀ n
  have T (n : ℕ) : Res (polar h).D v.V.valuation
      ((polar h).c^(n+1)*(derivative ℂ)^[n] (polar h).T)
      ((((n.factorial:ℚ)*a^n:ℚ):ℂ)*z) := by
    have ht₀ : Res (polar h).D v.V.valuation ((polar h).c*(polar h).T) z := by
      rw [mul_comm]; exact hz
    simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow] using jets hp hr ht₀ n
  simp only [columns,List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show wt 4 = 1 from rfl,pow_one,mul_comm,point,show spin 4 = 0 from rfl,pow_zero,mul_one]
    exact hx
  all_goals simp only [point,spin,Nat.reduceLT,↓reduceIte,pow_zero,pow_one,mul_one]
  · exact P 0
  · exact P 1
  · exact P 2
  · exact P 3
  · exact P 4
  · exact P 5
  · exact T 0
  · exact T 1
  · exact T 2
  · exact T 3
  · exact T 4
  · exact T 5

end Inputs

theorem at_place {b : Germ} (hr : Res w.D v.V.valuation b a) : v.At b a := by
  apply v.small_iff.mpr
  exact Evanescent.small hr (fun k => (v.V.valuation_le_one_iff _).mpr
    (v.bounded ((base w.k).algebraMap_mem k)))

/-- The derivative of the normalized residual has zero residue.
Undoing the scaling gives the required residue 7ab of c⁷δN. -/
theorem leading {b : ℂ} {N : Germ} (hp : w.p ≠ 0) (hr : Res w.D v.V.valuation w.L a)
    (hn : Res w.D v.V.valuation (w.c^7*N) b) : Leading w v N a b := by
  refine ⟨at_place hn,at_place ?_⟩
  have h7 : Res w.D v.V.valuation 7 7 := by
    simpa only [map_ofNat] using Res.const (D := w.D) (v := v.V.valuation) 7
  rw [w.apply,← mul_assoc,← pow_succ,scale_diff hp]
  simpa only [zero_add,Nat.cast_ofNat] using hn.deriv.add ((h7.mul hr).mul hn)

theorem unscale {b : ℂ} {N : Germ}
    (hn : Res w.D v.V.valuation (w.c^7*(360*N)) (360*b)) :
    Res w.D v.V.valuation (w.c^7*N) b := by
  have hs := (Res.const (D := w.D) (v := v.V.valuation) (360:ℂ)⁻¹).mul hn
  rw [mul_left_comm (w.c^7),← map_ofNat (algebraMap ℂ Germ) 360,← mul_assoc,← map_mul,
    inv_mul_cancel₀ (by norm_num : (360:ℂ) ≠ 0),map_one,one_mul,
    inv_mul_cancel_left₀ (by norm_num : (360:ℂ) ≠ 0)] at hs
  exact hs

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {v : Place (polar h).k (polar h).G}

/-- Both stationary comparisons in a single calculation. The place
may have residue field larger than ℂ. Only z² is prescribed. -/
theorem comparison (x a q b : ℚ) (f : FiniteFace (polar h) v)
    (g : Station (polar h) v x a q)
    (rates : ∀ z : ℂ, z^2 = (q:ℂ) → Rates x a z)
    (hb : value x a q (top row) = 360*b) :
    Leading (polar h) v (residual d s) a b := by
  let u : Signed (polar h) := ⟨f.hp,Complex.I,Complex.I_sq⟩
  have F : u.Regular := ⟨u.horizon.algebraMap_mem (d.profiles.n : ℂ),
    (accelerations u).1,(accelerations u).2⟩
  obtain ⟨z,hq,hz⟩ := root g.tval
  obtain ⟨hx,hr,ht⟩ := seeds F f g hz (rates z hq)
  obtain ⟨hfit,hc,he,_⟩ := checks
  have hen := row_res F f (y := input d s) (b := point x a z) hfit
    (slots_mem F)
    (fun _ hm i hi => slots_res hx hr ht f.hp i (suppOk_spec hc i (ne_of_gt
      ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll hm i)))))
  rw [source h,evaluate x a q hq he,hb,Rat.cast_mul,Rat.cast_ofNat] at hen
  exact leading f.hp hr (unscale hen)

end

end QS.ParticularAlg.Fast.Branch.Station
