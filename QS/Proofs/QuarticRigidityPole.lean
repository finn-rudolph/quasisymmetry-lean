module

public import QS.Proofs.QuarticRigidityArc
import QS.Lib.PressureRowModelVars
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! No nonconstant norm on the algebraic branch at constant k. Use Taylor series only at an
interior point, and a single place over the pole of x²+T² given by `place` in
`QuarticRigidityPlace`. -/

public section

namespace QS.Quartic.FixedK

open PressureRowModel Tables Pole Cert

variable {d : PressureData} {J : Set ℝ} {k : ℝ}

theorem pole_obstruction (h : FixedK d J k) (hr : BoundedRows d J)
    (hx : ∀ l ∈ J, deriv d.x l ≠ 0)
    (hT : ∀ l ∈ J, d.Yc l ≠ 0)
    (ha : ∃ p : Face.Bi, p ≠ 0 ∧ ∀ l ∈ J, Face.atPoint (d.x l) (d.Yc l) p = 0)
    (hm : ∀ l ∈ J, deriv (fun t => d.x t ^ 2 + d.Yc t ^ 2) l ≠ 0) : False := by
  letI : CharZero FieldAt := fieldCharZero
  obtain ⟨s,hs⟩ := h.nonempty
  let x := germ s d.x
  let T := germ s d.Yc
  let c₁ := 2*(k⁻¹)^2*d.profiles.n
  let c₀ := d.profiles.n^2 - (k⁻¹)^4*d.profiles.n^2
  let c := algebraMap ℝ FieldAt c₁
  let b := algebraMap ℝ FieldAt c₀
  have hn := h.regular.isOpen.mem_nhds hs
  have hx' := contDiffOn_x h.regular
  have ht' := contDiffOn_Yc h.regular
  have hd : ordinary x ≠ 0 := by rw [germ_deriv]; exact germ_ne (hx s hs)
  have he : ordinary (x^2+T^2) ≠ 0 := by
    unfold x T
    rw [← germ_norm (hx'.contDiffAt hn) (ht'.contDiffAt hn),germ_deriv]
    exact germ_ne (hm s hs)
  have hf : ordinary x = x^2+b+c*T := rate_form h hs
  obtain ⟨P,hP,hz⟩ := ha
  have hi : ¬ AlgebraicIndependent ℝ ![x,T] :=
    transfer_relation h.regular.isOpen hs hx' ht' hP hz
  have hv : ∀ E : IntermediateField ℝ FieldAt, x ∈ E → T ∈ E → ordinary x ∈ E := by
    intro E h1 h2
    rw [hf]
    exact add_mem (add_mem (pow_mem h1 2) (E.algebraMap_mem c₀))
      (mul_mem (E.algebraMap_mem c₁) h2)
  obtain ⟨v⟩ := place ordinary_deriv imag_sq ordinary_imag hd he hi hv
  have hx0 : x ≠ 0 := fun e => hd (by rw [e,ordinary_deriv.zero])
  have ht0 : T ≠ 0 := germ_ne (hT s hs)
  have hh : x^2+T^2 ≠ 0 := fun e => he (by rw [e,ordinary_deriv.zero])
  have hk : k ≠ 0 := by rw [← h.const s hs]; exact (h.regular.positive s hs).ne'
  have hc : c₁ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (inv_ne_zero hk))) h.regular.transverse
  have hj : Jet v (chart d s) c b (v.deg x) (v.deg T) := by
    refine ⟨ordinary_deriv, v.exact_deg hx0, v.exact_deg ht0, v.const c₀, ?_, hf, ?_, rfl,
      (germ_deriv s d.Yc).symm, rfl, ?_, ?_, ?_⟩
    · rw [chart_const h hs 1 (by decide),chart_const h hs 2 (by decide),
        show coords d (jets d) 1 s = k⁻¹ by change (d.k s)⁻¹ = k⁻¹; rw [h.const s hs],
        show coords d (jets d) 2 s = d.profiles.n by rfl]
      simp only [c,c₁,map_mul,map_ofNat,map_pow]
    · intro i hinds
      rw [chart_const h hs i hinds]
      exact v.const _
    · intro j hj
      unfold T
      rw [germ_deriv, germ_iterate]
      interval_cases j <;> rfl
    · refine transfer_poly h.regular.isOpen hs (jet_env h).smooth ?_
      intro l hl
      change PressureInput.val (coords d (jets d)) l jq2 = 0
      rw [jq2_val h l hl, (h.rows.1.2 l hl).1, mul_zero]
    · exact transfer_poly h.regular.isOpen hs (jet_env h).smooth (flow_rows h).1
  have hh' : v.Exact (x^2+T^2) 1 := ⟨hh, by rw [Place.deg, v.pole, neg_neg]⟩
  have hhj : Dynamics v c b (v.deg x) (v.deg T) :=
    ⟨ordinary_deriv, hj.hx,hj.ht,hh',real_exact v hc,hj.hb,ordinary_deriv.const _,
      ordinary_deriv.const _,hf,hj.acceleration,hj.quadratic,hj.diagonal,bounded_obstruction h hs hr hj⟩
  exact hhj.impossible

end QS.Quartic.FixedK
