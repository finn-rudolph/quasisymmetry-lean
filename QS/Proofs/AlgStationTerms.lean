module

public import QS.Proofs.AlgStationJets
public import QS.Proofs.AlgStationSeven
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scale by c = 1/p, including all lower weights. Adjoin k to the
signed horizon algebra, so that k and 1/k are both available. A term
of weight below seven carries a factor c in this differential algebra. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Station

open Signed MomentField Cert RowLift LaurentSeries

noncomputable section

variable {w : Polar} {v : Place w.k w.G} {u : Signed w}

def ringAt (u : Signed w) := Algebra.adjoin ℂ (insert w.k (u.horizon : Set Germ))

theorem inside (u : Signed w) : u.horizon ≤ ringAt u :=
  fun _ h => Algebra.subset_adjoin (Set.mem_insert_of_mem _ h)

theorem curvature (u : Signed w) : w.k ∈ ringAt u :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem reciprocal (u : Signed w) : w.k⁻¹ ∈ ringAt u := by
  have he : w.ell*w.k = w.k⁻¹ := by
    rw [Polar.ell,pow_two,mul_assoc,inv_mul_cancel₀ w.hk.ne_zero,mul_one]
  rw [← he]
  exact mul_mem (inside u u.ℓ.property) (curvature u)

theorem closed (F : u.Regular) : ∀ b ∈ ringAt u, w.D b ∈ ringAt u := by
  apply closedOn w (show ringAt u = Algebra.adjoin ℂ _ from rfl)
  intro b hb
  rcases hb with rfl|hb
  · have he : w.D w.k = w.k*(1-w.x) := by
      rw [w.apply,w.dk,Polar.x]
      linear_combination w.k*w.cp u.hp
    rw [he]
    exact mul_mem (curvature u) (sub_mem (one_mem _) (inside u u.x₀.property))
  exact inside u (F.closed b hb)

theorem finite (f : FiniteFace w v) (u : Signed w) {b : Germ} (hb : b ∈ ringAt u) :
    OrdGe v.o b 0 := by
  induction hb using Algebra.adjoin_induction with
  | algebraMap c => exact v.bounded ((base w.k).algebraMap_mem _)
  | add _ _ _ _ i j => exact v.order.ge_add i j
  | mul _ _ _ _ i j => exact (v.order.ge_mul i j).mono (by norm_num)
  | mem t ht =>
    rcases ht with rfl|ht
    · exact v.bounded (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))
    exact bounded f u _ ht

theorem rate (u : Signed w) : w.L = u.rate₀.val := by
  change _ = w.a-u.b*u.t
  rw [u.rate]; rfl

theorem lower (F : u.Regular) (f : FiniteFace w v) {b : Germ} (hb : b ∈ ringAt u) :
    Res w.D v.V.valuation (w.c*b) 0 := by
  apply Res.of_small
  apply Evanescent.stable
  intro n
  apply v.small_iff.mp
  suffices ∃ d ∈ ringAt u, w.D^[n] (w.c*b) = w.c*d by
    obtain ⟨d,hd,he⟩ := this
    rw [he,mul_comm]
    exact f.pole.scale (finite f u hd)
  induction n with
  | zero => exact ⟨_,hb,rfl⟩
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨w.D d-w.L*d,sub_mem (closed F _ hd)
      (mul_mem (by rw [rate u]; exact inside u u.rate₀.property) hd),?_⟩
    rw [Function.iterate_succ_apply',he,w.D.leibniz,w.dc u.hp,smul_eq_mul,smul_eq_mul,Polar.L]
    ring

theorem scale_mono (c : Germ) (y : ℕ → Germ) {m : ℕ} (hm : m < 256^48) :
    c^degree m * mono y m = mono (fun i => c^wt i * y i) m := by
  rw [mono_eq_prod_lt _ hm,mono_eq_prod_lt _ hm,degree]
  generalize 48 = j
  induction j with
  | zero => simp [Weight.total]
  | succ j ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,← ih]
    change c^(Weight.total wt m j + wt j * digit m j) * _ = _
    rw [pow_add,pow_mul,mul_mul_mul_comm,← mul_pow]

theorem mono_mem {A : Subalgebra ℂ Germ} {m : ℕ} {y : ℕ → Germ}
    (hy : ∀ i, digit m i ≠ 0 → y i ∈ A) : mono y m ∈ A := by
  apply prod_mem
  intro i _
  by_cases hd : digit m i = 0
  · rw [hd,pow_zero]; exact one_mem _
  exact pow_mem (hy i hd) _

theorem mono_res {m : ℕ} {y : ℕ → Germ} {b : ℕ → ℂ}
    (hy : ∀ i, digit m i ≠ 0 → Res w.D v.V.valuation (y i) (b i)) :
    Res w.D v.V.valuation (mono y m) (mono b m) := by
  suffices ∀ n : ℕ, Res w.D v.V.valuation
      (∏ i ∈ Finset.range n, y i ^ digit m i) (∏ i ∈ Finset.range n, b i ^ digit m i) from
    this m
  intro n
  induction n with
  | zero => simp only [Finset.range_zero,Finset.prod_empty]; exact .one
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    apply ih.mul
    by_cases hd : digit m n = 0
    · rw [hd,pow_zero,pow_zero]; exact .one
    have hh := hy n hd
    generalize digit m n = j
    induction j with
    | zero => rw [pow_zero,pow_zero]; exact .one
    | succ j hj => rw [pow_succ,pow_succ]; exact hj.mul hh

/-- Simultaneous leading term and all derivative estimates for a
polynomial. Only weight-seven monomials need specified residues. -/
theorem row_res (F : u.Regular) (f : FiniteFace w v) {p : CPoly}
    {y : ℕ → Germ} {b : ℕ → ℂ} (hp : fits p = true)
    (hy : ∀ i, w.c^wt i * y i ∈ ringAt u)
    (ht : ∀ t ∈ top p, ∀ i, digit t.2 i ≠ 0 →
      Res w.D v.V.valuation (w.c^wt i * y i) (b i)) :
    Res w.D v.V.valuation (w.c^7 * eval y p) (eval b (top p)) := by
  induction p with
  | nil => simp only [top,List.filter_nil,eval_nil,mul_zero]; exact .zero
  | cons t p ih =>
    simp only [fits,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    have hh := ih hp.2 (fun r hr =>
      ht r (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hr).1,
        (List.mem_filter.mp hr).2⟩))
    have hz : Res w.D v.V.valuation (t.1:Germ) (t.1:ℂ) := by
      simpa only [map_intCast] using (Res.const (D := w.D) (v := v.V.valuation) (t.1:ℂ))
    rw [eval_cons,mul_add,mul_left_comm]
    rcases hp.1.2.lt_or_eq with hd|hd
    · have htop : top (t::p) = top p := by simp [top,hd.ne]
      rw [htop,← zero_add (eval b (top p))]
      apply Res.add _ hh
      rw [← mul_zero (t.1:ℂ)]
      apply hz.mul
      rw [show 7 = 1+(6-degree t.2)+degree t.2 by omega,pow_add,mul_assoc,
        scale_mono w.c y hp.1.1,pow_add,pow_one,mul_assoc]
      exact lower F f (mul_mem (pow_mem (inside u u.c₀.property) _)
        (mono_mem (fun i _ => hy i)))
    have htop : top (t::p) = t::top p := by simp [top,hd]
    rw [htop,eval_cons]
    apply Res.add _ hh
    apply hz.mul
    rw [← hd,scale_mono w.c y hp.1.1]
    exact mono_res (ht t (by rw [htop]; exact List.mem_cons_self))

end

end QS.ParticularAlg.Fast.Branch.Station
