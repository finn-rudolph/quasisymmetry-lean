module

public import QS.Proofs.TransverseAlgDimension
public import QS.Lib.MomentFieldDependenceSeries
import QS.Lib.MomentFieldCoefData
import QS.Lib.MomentFieldCoefficientMinpoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! An obstruction to a stationary direction. If K'=2K, a horizontal leading term cannot be the
derivative of an algebraic function. Use Puiseux coefficients in a pole with slow rate. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc

variable {v : QS.MixedArc.Place F} {K J Z f : F} {s w : ℚ}

private theorem coef_obstruction {κ : Type} [Field κ] [CharZero κ] [Algebra ℝ κ]
    {δ : κ → κ} (hd : IsRealDeriv δ) {r j u a : κ} (dj : δ j = 0)
    (dr : δ r = 1) (du : δ u = 0)
    (ha : IsAlgebraic (IntermediateField.adjoin ℝ ({j,r} : Set κ)) a)
    (e : u = 2*r*δ a) : u = 0 := by
  have h : IntermediateField.adjoin ℝ ({j,r} : Set κ) ≤
      (IntermediateField.adjoin (constants hd) ({r} : Set κ)).restrictScalars ℝ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with h|h
    · rw [h]
      exact IntermediateField.algebraMap_mem _ (⟨j,dj⟩ : constants hd)
    rw [Set.mem_singleton_iff.mp h]
    exact IntermediateField.subset_adjoin _ _ (by simp)
  have q : IsAlgebraic (IntermediateField.adjoin (constants hd) ({r} : Set κ)) a :=
    ha.tower_top_of_subalgebra_le h
  have m : u/2 ∈ constants hd := by
    change δ (u/2) = 0
    rw [hd.div_ofNat,du,zero_div]
  have t := hd.const_eq_zero_of_isAlgebraic (fun _ h => h) dr q m (by linear_combination -e/2)
  linear_combination 2*t

private theorem scaled_zero {M : IntermediateField ℝ F}
    {κ : Type} [Field κ] [Algebra ℝ κ] {c : ℚ → M → κ}
    (hc : IsSeriesCoef (fun u : M => s*v.ord u) c) (hs : 0 < s)
    {x : M} {q : ℚ} (h : v.Small (x:F) q) : c (s*q) x = 0 := by
  rcases h with h|h
  · rw [show x = 0 from Subtype.ext h,hc.coef_zero]
  by_cases n : x = 0
  · rw [n,hc.coef_zero]
  exact hc.low _ _ n (mul_lt_mul_of_pos_left h hs)

set_option maxHeartbeats 800000 in -- combine the two coefficients over a finitely generated subfield
/-- For Z a pole, specialize at order ord(f)+w for w positive.
The chain rule uses the strict inequality on E Z in both applications. -/
theorem no_log (hj : J^2 = -1) (tk : Transcendental ℝ K)
    (unit : ∀ c ∈ IntermediateField.adjoin ℝ ({J,K} : Set F), c ≠ 0 → v.ord c = 0)
    (dk : v.D K = 2*K) (zn : Z ≠ 0) (zl : v.ord Z < 0)
    (af : IsAlgebraic (IntermediateField.adjoin ℝ ({J,K,Z} : Set F)) f)
    (ad : IsAlgebraic (IntermediateField.adjoin ℝ ({J,K,Z} : Set F)) (v.D f))
    (fn : f ≠ 0) (hw : 0 < w)
    (dz : v.Small (v.D Z) (v.ord Z+w))
    (df : v.Exact (v.D f) (v.ord f+w))
    (dd : v.Small (v.D (v.D f)) (v.ord f+w)) : False := by
  let M := IntermediateField.adjoin ℝ ({J,K,Z,f,v.D f} : Set F)
  have mJ : J ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have mK : K ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have mZ : Z ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have mf : f ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  have md : v.D f ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  let s := (-v.ord Z)⁻¹
  have hs : 0 < s := inv_pos.mpr (neg_pos.mpr zl)
  have eq : s*v.ord Z = -1 := by
    unfold s
    rw [inv_neg,neg_mul,inv_mul_cancel₀ zl.ne]
  have alg : ∀ x ∈ M, IsAlgebraic (IntermediateField.adjoin ℝ ({J,K,Z} : Set F)) x := by
    let N := IntermediateField.adjoin ℝ ({J,K,Z} : Set F)
    have h : M ≤ (algebraicClosure N F).restrictScalars ℝ := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with h|h|h|h|h
      · rw [h]; exact IntermediateField.algebraMap_mem (algebraicClosure N F)
          (⟨_,IntermediateField.subset_adjoin ℝ _ (by simp)⟩ : N)
      · rw [h]; exact IntermediateField.algebraMap_mem (algebraicClosure N F)
          (⟨_,IntermediateField.subset_adjoin ℝ _ (by simp)⟩ : N)
      · rw [h]; exact IntermediateField.algebraMap_mem (algebraicClosure N F)
          (⟨_,IntermediateField.subset_adjoin ℝ _ (by simp)⟩ : N)
      · rw [h]; exact mem_algebraicClosure_iff.mpr af
      rw [Set.mem_singleton_iff.mp h]; exact mem_algebraicClosure_iff.mpr ad
    exact fun x hx => mem_algebraicClosure_iff.mp (h hx)
  obtain ⟨κ,iκ,aκ,δ,c,r,d,hd,hc,_,hr,ha,chain,term,bound⟩ :=
    exists_puiseux_coef hj (F := M) ⟨_,Set.toFinite _,rfl⟩ mJ mK mZ tk alg
      (CoefSeries.isOrder_scale v.ho hs) (fun x hx n => by rw [unit x hx n,mul_zero]) zn eq
  let _ : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℝ κ).injective
  let k : M := ⟨K,mK⟩
  let g : M := ⟨f,mf⟩
  let u : M := ⟨v.D f,md⟩
  have kn := tk.ne_zero
  have eK : v.Exact K 0 := ⟨kn,unit _ (IntermediateField.subset_adjoin ℝ _ (by simp)) kn⟩
  have e2 : v.Exact (2*K) 0 := by simpa using (v.num 2).mul eK
  have dr (x : M) (n : (x:F) ≠ 0) :
      v.Small (v.D x-2*K*(r x:F)) (v.ord x+w) := by
    have h := bound x (fun t => n (by rw [t]; rfl))
    have b : v.Bound (d x:F) (-v.ord Z + v.ord x) := by
      rcases h with h|h
      · exact Or.inl h
      right
      apply le_of_mul_le_mul_left _ hs
      rw [mul_add,mul_neg,eq]
      linarith
    rw [chain v.D v.hd (v.hd.deriv_eq_zero_of_sq_eq_neg_one hj) x,dk,add_sub_cancel_left]
    exact (dz.mul b).mono (by linarith)
  have h₁ : v.Small (u-2*k*r g : M).val (v.ord f+w) := dr g fn
  have h₂ : v.Small (r u:F) (v.ord f+w) := by
    have h := dr u df.ne
    have b : v.Small (2*K*(r u:F)) (v.ord f+w) := by
      have h' := h.mono (show v.ord f+w ≤ v.ord u+w by
        change _ ≤ v.ord (v.D f)+w
        rw [df.ord_eq]; linarith)
      change v.Small (v.D (v.D f)-2*K*(r u:F)) _ at h'
      simpa only [sub_sub_cancel] using dd.sub h'
    simpa using b.cancel e2
  have h₃ : v.Bound (r g:F) (v.ord f+w) := by
    have h := df.bound.sub (dr g fn).bound
    change v.Bound (v.D f-(v.D f-2*K*(r g:F))) _ at h
    rw [sub_sub_cancel] at h
    simpa using h.cancel e2
  let q := s*(v.ord f+w)
  have rge : OrdGe (fun x : M => s*v.ord x) (r g) q := by
    rcases h₃ with e|e
    · exact Or.inl (Subtype.ext e)
    exact Or.inr (mul_le_mul_of_nonneg_left e hs.le)
  have kge : OrdGe (fun x : M => s*v.ord x) k 0 := Or.inr (by
    change 0 ≤ s*v.ord K
    rw [eK.ord_eq,mul_zero])
  have nge : OrdGe (fun x : M => s*v.ord x) 2 0 := Or.inr (by
    change 0 ≤ s*v.ord (2:F)
    rw [(v.num 2).ord_eq,mul_zero])
  have j : δ (c 0 ⟨J,mJ⟩) = 0 := by
    have a : (⟨J,mJ⟩ : M)^2 = -1 := Subtype.ext hj
    have e : OrdGe (fun x : M => s*v.ord x) ⟨J,mJ⟩ 0 :=
      Or.inr (by simp [unit J (IntermediateField.subset_adjoin ℝ _ (by simp))
        (show J ≠ 0 by intro e; rw [e] at hj; norm_num at hj)])
    apply hd.deriv_eq_zero_of_sq_eq_neg_one
    rw [pow_two,← hc.coef_mul_const e e,← pow_two,a,hc.coef_neg,hc.coef_one]
  have u₀ : δ (c q u) = 0 := by
    rw [← term]
    exact scaled_zero hc hs h₂
  have t : c q u = 2*c 0 k*δ (c q g) := by
    have h : c q (u-2*k*r g) = 0 := scaled_zero hc hs h₁
    rw [hc.coef_sub,mul_assoc,hc.coef_mul_const nge
      (show OrdGe (fun x : M => s*v.ord x) (k*r g) q from by
        rcases h₃ with e|e
        · exact Or.inl (by rw [show r g = 0 from Subtype.ext e,mul_zero])
        by_cases t : (r g:F) = 0
        · exact Or.inl (by rw [show r g = 0 from Subtype.ext t,mul_zero])
        right
        change _ ≤ s*v.ord (K*(r g:F))
        rw [v.ho.mul _ _ kn t,eK.ord_eq,zero_add]
        exact mul_le_mul_of_nonneg_left e hs.le),
      hc.coef_mul_const kge rge,hc.coef_ofNat,term,← mul_assoc] at h
    exact sub_eq_zero.mp h
  have a := coef_obstruction hd j hr u₀ (ha q g) t
  have n := hc.lead u (fun t => df.ne (by change (u:F) = 0; rw [t]; rfl))
  rw [show s*v.ord u = q by change s*v.ord (v.D f) = q; rw [df.ord_eq]] at n
  exact n a

end Fast.Conic

end

end QS.RankTransverse.V
