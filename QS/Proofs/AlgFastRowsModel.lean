module

public import QS.Proofs.AlgFastRowsRead
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Match the free slots and the Riccati row of the short table. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ} {w : Frame p s F}
  {f : F⸨X⸩} {n d : ℤ} {b : Budget F}

theorem cancel {k : ℕ} (h : Bound b n d ((k:F⸨X⸩)*f)) (hk : k ≠ 0) :
    Bound b n d f := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  constructor
  · intro i hi
    have he := h.reg i hi
    rw [coeff_nat] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hk)
  · intro i hi
    have he := h.coeff i hi
    rw [coeff_nat] at he
    exact he.cancel hk

theorem singleton (y : ℕ → F) (t : ℤ × ℕ) (ht : digit t.2 0 = 1) :
    val (atZ y) (raw [t]) = single 1 ((val (atZ y) (raw [t])).coeff 1) := by
  change Cert.eval (atZ y) [t] = single 1 ((Cert.eval (atZ y) [t]).coeff 1)
  rw [eval_cons,eval_nil,add_zero,term_atZ,ht,Nat.cast_one,coeff_single_same]

theorem tilt_series (w : Frame p s F) :
    (table w).X = single 1 (w.X.coeff 1) := by
  rw [← tilt w]
  exact singleton (read w) (entry 1 0 0 1 0 1) (by decide)

theorem x_bound (h : Seed w) : Bound (budget w) 14 1 (table w).X := by
  rw [tilt_series]
  obtain ⟨c,hc⟩ := h.tilt
  rw [← hc]
  exact .single (by decide) (by rw [sub_self]; exact .scalar _ _)

theorem v_bound (h : Seed w) : Bound (budget w) 14 0 (table w).V :=
  (values h).tested (p := vTable.terms) (d := 0) (by decide +kernel)

theorem u_bound (h : Seed w) : Bound (budget w) 14 0 (table w).U :=
  (values h).tested (p := uTable.terms) (d := 0) (by decide +kernel)

theorem nil_of_bound (h : Seed w) (hf : Bound (budget w) 14 0 f) (i : ℤ) (hi : i ≤ 14) :
    Ends w.L (f.coeff i) := by
  have hd := hf.coeff i hi
  rw [sub_zero] at hd
  suffices ∀ k : ℕ, Deg (w.U.coeff 3) (w.U.coeff 4) (i - 3*k) (w.L^[k] (f.coeff i)) from
    ⟨5,(this 5).eq_zero (by omega)⟩
  intro k
  induction k with
  | zero => rw [Nat.cast_zero,mul_zero,sub_zero]; exact hd
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add,mul_one,← sub_sub]
    exact h.slopes.lower ih

theorem model (h : Seed w) : Model w (table w) (budget w) 14 2 := by
  have hx := (x_bound h).weaken (by decide : (0:ℤ) ≤ 1)
  have hv₁ : (table w).V.coeff 1 = 0 := empty (q := vTable) (k := 1) (by decide +kernel) (read w)
  have hv₂ : (table w).V.coeff 2 = 0 := empty (q := vTable) (k := 2) (by decide +kernel) (read w)
  refine ⟨h.slopes,by decide,hx,v_bound h,u_bound h,center w,?_,?_,?_,?_⟩
  · exact fun i _ hi => ⟨nil_of_bound h hx i hi,nil_of_bound h (v_bound h) i hi,
      nil_of_bound h (u_bound h) i hi⟩
  · rw [coeff_sub,tilt,sub_self]
    exact .zero _ _
  · rintro i (rfl|rfl)
    · rw [coeff_sub,hv₁,h.speed,sub_zero]; exact .zero _ _
    · rw [coeff_sub,hv₂,sub_zero]
      obtain ⟨c,hc⟩ := h.second
      rw [← hc,sub_self]
      exact .scalar _ _
  · rintro i (rfl|rfl|rfl) <;>
      rw [coeff_sub] <;> simp only [(spins w).1,(spins w).2.1,(spins w).2.2,sub_self] <;>
      exact .zero _ _

theorem ric (h : Seed w) : Bound (budget w) 14 2 ((table w).ric w) := by
  have hz : step w.L (table w).V 1 (table w).X = 0 := by
    have hx : delta w.L (table w).X = (table w).X := by
      ext i
      rw [coeff_delta,tilt_series]
      by_cases he : i = 1
      · rw [he,coeff_single_same,w.first.1,Int.cast_one,one_mul,add_zero]
      · rw [coeff_single_of_ne he,map_zero,mul_zero,add_zero]
    rw [step,hx,Nat.cast_one,one_mul,sub_self,mul_zero]
  have hl := Bound.scalar (n := 14) (b := budget w) w.κ⁻¹
  have hn := Bound.scalar (n := 14) (b := budget w) (p.profiles.n:ℂ)
  have h₂ : Bound (budget w) 14 0 (2:F⸨X⸩) := by simpa using Bound.int (n := 14) (b := budget w) 2
  have he (k : ℤ) (hk : 2 ≤ k) : Bound (budget w) 14 2 (mon F k) :=
    (Bound.monomial (i := k) (by omega)).weaken hk
  unfold Triple.ric
  dsimp only
  rw [hz,zero_sub]
  apply Bound.neg
  refine Bound.add ((x_bound h).pow 2) ?_
  refine Bound.add (Bound.add ?_ ?_) ?_
  · exact (((he 6 (by decide)).mul₀ (hl.pow 4)).neg).mul₀ (hn.pow 2)
  · exact (he 3 (by decide)).mul₀ (((h₂.mul₀ (hl.pow 2)).mul₀ hn).mul₀ (u_bound h))
  · exact (he 2 (by decide)).mul₀ (hn.pow 2)

end

end QS.ParticularAlg.Fast.Rows.Code
