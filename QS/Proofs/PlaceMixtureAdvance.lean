module

public import QS.Proofs.PlaceMixtureCrossFit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! No fractional error at either step in J. The scalar identities
are separate from the valuation argument. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

namespace Cross

structure Tests : Prop where
  fifth : ∀ {a : ℕ → ℂ}, Legal a 1 → a 18 ≠ 0 →
    firstQ.val a = 0 → (ric false).val a = 0 → (q false).val a = 0 →
    (cRow false).val a = 0 → (mRow false).val a = 0 → a 13 = 0 ∧ a 14 = 0
  half : ∀ {a : ℕ → ℂ}, Legal a 4 → a 25 = 89/192-3*(a 35*a 2)/4 →
    firstM.val a = 0 → (ric true).val a = 0 → (q true).val a = 0 →
    (cRow true).val a = 0 → (mRow true).val a = 0 → nRow.val a = 0 → a 13 = 0 ∧ a 14 = 0

theorem Stage.zero {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
    {k x p Y u w f : F} {h : Curve F k} {e : ℕ → ℂ} {j T d s : ℂ} {b : Bool}
    (l : Stage h v x p Y e j T d s b u w f) (tests : Tests)
    (hn : eval (jet h x p Y e) Spin.exactN = 0) : d = 0 ∧ s = 0 := by
  obtain ⟨A,V,Z,H⟩ := l.projected
  have I := l.input A V Z
  have hL := l.legal A V Z
  have h₁ := H.riccati
  have h₂ := H.vanish Spin.q_bound l.base.rows.q
  have h₃ := H.vanish Spin.c_bound l.base.rows.C
  have h₄ := H.vanish Spin.m_bound l.base.rows.m
  cases b
  · exact tests.fifth hL l.base.ht (I.vanish Spin.q_bound l.base.rows.q) h₁ h₂ h₃ h₄
  have he := l.ng
  norm_num [moduli] at he
  have hb := (l.base.quarter (by linear_combination he/4)).2
  exact tests.half hL hb (I.vanish Spin.m_bound l.base.rows.m) h₁ h₂ h₃ h₄ (H.vanish Spin.n_bound hn)

end Cross

namespace Spin

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t P U : ℂ} {b : Case} {R : ℚ} {m : ℕ}

theorem Common.advance (l : Common h v x p Y e j t b) (tests : Cross.Tests)
    (hn : eval (jet h x p Y e) exactN = 0) (hm : m = 0 ∨ m = 1)
    (hu : u = if m = 0 then 0 else k⁻¹)
    (st : Step v k⁻¹ w m R 0)
    (hR : (m:ℚ) < R) (hS : R < m+1)
    {A : ℂ}
    (hx : Rep v u 0 w x ⟨j*e 2,j*t*b.x₁,0,A⟩)
    (hp : Rep v u 0 w (p-x) ⟨j*e 2*b.speed,j*t*(b.p₁ (t^2) e-b.x₁),0,P⟩)
    (hy : Rep v u 0 w (k⁻¹*Y) ⟨t,t^2/e 2*b.u₁ (t^2) e,0,U⟩)
    (he : ¬(A = 0 ∧ P = 0 ∧ U = 0)) : False := by
  have h₂ : R < 2 := by rcases hm with rfl|rfl <;> norm_num at hS <;> linarith
  have hf : Frame h v k⁻¹ u 0 w 0 0 R := by
    rcases hm with rfl | rfl
    · simp [hu]; exact st.one h
    · simp [hu]; exact st.two h
  have hz : Variation v u 0 w k⁻¹ (Four.scalar 0) := by
    rcases hm with rfl | rfl
    · have h₀ := st.limit
      rw [limit_zero,map_div₀,div_lt_one₀ st.fp] at h₀
      exact ⟨0,0,by simpa [Rep,vec,Four.scalar] using h₀⟩
    exact ⟨1,0,by simpa [Rep,vec,Four.scalar,hu] using st.fp⟩
  have hst : v (k⁻¹^2) < v w := by
    rw [← ord_lt st.nf (pow_ne_zero _ st.nz),(ord_isOrder v).pow st.nz]
    rw [st.ratio,div_lt_iff₀ ((ord_pos st.nz).mpr st.sz)] at h₂
    simpa using h₂
  have hz4 : v (k⁻¹^4) < v (w*w) := by
    rw [show (4 : ℕ) = 2+2 from rfl,pow_add,map_mul,map_mul]
    exact (mul_le_mul_left hst.le _).trans_lt (mul_lt_mul_of_pos_left hst st.fp)
  have hw := (show v (w*w) < v w by rw [map_mul]; exact mul_lt_of_lt_one_right st.fp st.st)
  have hh := hz4.trans hw
  obtain ⟨rfl,rfl,hr⟩ := l.fraction (by linarith) h₂.ne hf hz hh
    ⟨_,_,hx⟩ ⟨_,_,hp⟩ ⟨_,_,hy⟩ he
  have ht := l.ht
  have hj := l.nj
  let d := P / (j*e 2)
  let s := U / t
  have hd : j*e 2*d = P := mul_div_cancel₀ _ hj
  have hs : t*s = U := mul_div_cancel₀ _ ht
  suffices d = 0 ∧ s = 0 by
    exact he ⟨rfl,by rw [← hd,this.1,mul_zero],by rw [← hs,this.2,mul_zero]⟩
  rcases hr with ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · have hm0 : m = 0 := by rcases hm with rfl|rfl; rfl; norm_num at hR
    subst m
    simp at hu
    subst u
    refine Cross.Stage.zero (v := v) (b := false) (j := j) (T := t) (u := 0) (w := w) (f := w*w) ?_ tests hn
    refine ⟨l,by norm_num [Cross.moduli,hg],?_,st.fifths h,hz4,hh,?_,?_,?_,?_⟩
    · norm_num [Cross.expIn]; push_cast at hf; exact hf
    · have h₀ := st.limit
      rw [limit_zero,map_div₀,div_lt_one₀ st.fp] at h₀
      simpa using h₀
    · simpa [Rep,vec] using hx
    · simpa [Rep,vec,hd,Case.speed] using hp
    · simpa [Rep,vec,hs] using hy
  have hm1 : m = 1 := by rcases hm with rfl|rfl; norm_num at hS; rfl
  subst m
  simp at hu
  subst u
  have hz' : v (w*w) < v (k⁻¹*w) := by
    rw [map_mul,map_mul]
    exact mul_lt_mul_of_pos_right (by simpa using st.sf) st.fp
  refine Cross.Stage.zero (v := v) (b := true) (j := j) (T := t) (u := k⁻¹) (w := w) (f := k⁻¹*w) ?_ tests hn
  refine ⟨l,by norm_num [Cross.moduli,hg],?_,st.halves h,hz4.trans hz',hh,?_,?_,?_,?_⟩
  · norm_num [Cross.expIn]; push_cast at hf; exact hf
  · simpa using st.fp
  · rw [show 2*(j*t) = j*t*Case.full.x₁ by norm_num [Case.x₁,Case.speed]; ring]
    exact hx
  · rw [hd,show (-7/6)*(j*t) = j*t*(Case.full.p₁ (t^2) e-Case.full.x₁) by
      rw [(l.quarter hg).1]; norm_num [Case.x₁,Case.speed]; ring]
    simpa [Case.speed] using hp
  · rw [hs,show 5/6*(t^2*(e 2)⁻¹) = t^2/e 2*Case.full.u₁ (t^2) e by
      rw [Case.u₁,(l.quarter hg).1]; ring]
    exact hy

end Spin
end
end QS.PressurePlace.LiftJet
