module

public import QS.Proofs.TransverseInvSystem
public import QS.Proofs.TransverseInvGlue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

/-! From formal invariants at single centers to actual smooth invariants on an open interval. No
passage from a flat germ to a neighborhood is used. Either both derivatives vanish on the
entire interval, or there is an interval where one is nowhere zero and all centers give
repeated roots. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.PressureRowModel QS.RankOne QS.RankDisk Set PowerSeries

noncomputable section

variable {R : Type*} [CommRing R]

def Jet.rad (z : Jet R) : R := z.K * z.X ^ 2 + z.r
def Jet.mom (z : Jet R) : R := z.K * z.X * z.p + z.T

def FormalMoving : Prop :=
  ∀ z : Jet ℝ⟦X⟧, Germ z → z.D z.K ≠ 0 →
    (z.D z.rad = 0 ∧ z.D z.mom = 0) ∨ Repeated z.K (z.D z.K)

def FormalConstant : Prop :=
  ∀ z : Jet ℝ⟦X⟧, Germ z → z.D z.K = 0 → z.D z.T = 0

variable {d : Data} {J : Set ℝ}

def rad (d : Data) (l : ℝ) : ℝ := d.K l * d.X l ^ 2 + 1 / d.K l
def mom (d : Data) (l : ℝ) : ℝ := d.K l * d.X l * d.pD l + d.T l

theorem On.rad (H : On d J) : Rep (realJet d H.isOpen).rad (V.rad d) := fun l => by
  simp only [Jet.rad, map_add, map_mul, map_pow, H.K l, H.X l, H.r l, V.rad, one_div]

theorem On.mom (H : On d J) : Rep (realJet d H.isOpen).mom (V.mom d) := fun l => by
  simp only [Jet.mom, map_add, map_mul, H.K l, H.X l, H.p l, H.T l, V.mom]

theorem value_of_D_zero (o : IsOpen J) (l : J) {u : smooth J} {f : ℝ → ℝ}
    (h : Rep u f) (he : d⁄dX (series o l u) = 0) : deriv f l = 0 := by
  rw [← series_D] at he
  rw [← Rep.deriv o h l, ← series_val o, he, map_zero]

theorem continuous_rep (o : IsOpen J) {u : smooth J} {f : ℝ → ℝ}
    (h : Rep u f) {t : ℝ} (ht : t ∈ J) : ContinuousAt f t :=
  ((contDiffOn_extend u).continuousOn.continuousAt (o.mem_nhds ht)).congr
    (extend_eventuallyEq o h ht)

theorem const_of_rep {a b : ℝ} (hab : a < b)
    {u : smooth (Ioo a b)} {f : ℝ → ℝ} (h : Rep u f)
    (he : ∀ t ∈ Ioo a b, deriv f t = 0) :
    ∃ c : ℝ, ∀ t ∈ Ioo a b, f t = c := by
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr hab
  refine ⟨f m, fun t ht => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo ?_ he ht hm⟩
  intro l hl
  exact ((differentiableAt_extend isOpen_Ioo u hl).congr_of_eventuallyEq
    (extend_eventuallyEq isOpen_Ioo h hl).symm).differentiableWithinAt

theorem constant_of_formal (hf : FormalConstant) : ConstantInvariants := by
  intro d a b hab hv hr he rows hg hk
  have H : On d (Ioo a b) := ⟨hr, isOpen_Ioo, hv, he⟩
  have hK : δ isOpen_Ioo (realJet d H.isOpen).K = 0 := by
    apply ext_ev
    intro l
    rw [Rep.deriv isOpen_Ioo H.K l, (hasDerivAt_K hr l).deriv, hk l l.2, mul_zero, map_zero]
  refine ⟨a,b,hab,Subset.rfl, const_of_rep hab H.T ?_⟩
  intro t ht
  let l : Ioo a b := ⟨t,ht⟩
  apply value_of_D_zero isOpen_Ioo l H.T
  apply hf _ (H.germ rows l (hg t ht))
  change d⁄dX (series isOpen_Ioo l (realJet d H.isOpen).K) = 0
  rw [← series_D, hK, map_zero]

theorem repeated_on (hf : FormalMoving) {a b : ℝ} (hab : a < b)
    (H : On d (Ioo a b)) (rows : d.TransverseRowsOn (Ioo a b))
    (hg : ∀ t ∈ Ioo a b, 0 < d.G t) (hk : ∀ t ∈ Ioo a b, deriv d.K t ≠ 0)
    (hx : ∀ t ∈ Ioo a b, ¬ (deriv (rad d) t = 0 ∧ deriv (mom d) t = 0)) :
    ∃ r α β : ℝ, ∀ t ∈ Ioo a b, deriv d.K t ^ 2 = (d.K t - r) ^ 2 * (α * d.K t + β) := by
  apply glue_repeated hab H.K (K_contDiff H.reg) hk
  intro l
  have hd : (expandAt d H.isOpen l).D (expandAt d H.isOpen l).K ≠ 0 :=
    fun e => hk l l.2 (value_of_D_zero H.isOpen l H.K e)
  rcases hf _ (H.germ rows l (hg l l.2)) hd with ⟨h₁,h₂⟩ | hy
  · have e₁ : (expandAt d H.isOpen l).rad =
        series H.isOpen l (realJet d H.isOpen).rad := by
      rw [Jet.rad, Jet.rad, map_add, map_mul, map_pow]; rfl
    have e₂ : (expandAt d H.isOpen l).mom =
        series H.isOpen l (realJet d H.isOpen).mom := by
      rw [Jet.mom, Jet.mom, map_add, map_mul, map_mul]; rfl
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact (hx l l.2 ⟨value_of_D_zero H.isOpen l H.rad h₁,
      value_of_D_zero H.isOpen l H.mom h₂⟩).elim
  · rw [series_D]
    exact hy

theorem moving_of_formal (hf : FormalMoving) : MovingInvariants := by
  intro d a b hab hv hr he rows hg hk
  have H : On d (Ioo a b) := ⟨hr, isOpen_Ioo, hv, he⟩
  by_cases h : ∀ t ∈ Ioo a b, deriv (rad d) t = 0 ∧ deriv (mom d) t = 0
  · obtain ⟨r,hr⟩ := const_of_rep hab H.rad (fun t ht => (h t ht).1)
    obtain ⟨Z,hZ⟩ := const_of_rep hab H.mom (fun t ht => (h t ht).2)
    exact ⟨a,b,hab,Subset.rfl,Or.inl ⟨r,Z,fun t ht => ⟨hr t ht,hZ t ht⟩⟩⟩
  · push Not at h
    obtain ⟨x,hx,hn⟩ := h
    have hn' : ¬ (deriv (rad d) x = 0 ∧ deriv (mom d) x = 0) := fun k => hn k.1 k.2
    have hnbr : ∀ᶠ t in nhds x, t ∈ Ioo a b ∧
        ¬ (deriv (rad d) t = 0 ∧ deriv (mom d) t = 0) := by
      have mem := isOpen_Ioo.mem_nhds hx
      by_cases h₁ : deriv (rad d) x = 0
      · have h₂ : deriv (mom d) x ≠ 0 := fun hz => hn' ⟨h₁,hz⟩
        have hc := continuous_rep H.isOpen (Rep.deriv H.isOpen H.mom) hx
        filter_upwards [mem, hc.eventually_ne h₂] with y hy hy'
        exact ⟨hy,fun e => hy' e.2⟩
      · have hc := continuous_rep H.isOpen (Rep.deriv H.isOpen H.rad) hx
        filter_upwards [mem, hc.eventually_ne h₁] with y hy hy'
        exact ⟨hy,fun e => hy' e.1⟩
    obtain ⟨ε,hε,hsub⟩ := eventually_Ioo hnbr
    have sub : Ioo (x-ε) (x+ε) ⊆ Ioo a b := fun y hy => (hsub y hy).1
    have ne : x-ε < x+ε := by linarith
    refine ⟨x-ε,x+ε,ne,sub,Or.inr (repeated_on hf ne
      ⟨hr,isOpen_Ioo,hv,fun t ht => he t (sub ht)⟩ (fun t ht => rows t (sub ht))
      (fun t ht => hg t (sub ht)) (fun t ht => hk t (sub ht)) (fun t ht => (hsub t ht).2))⟩

end

end QS.RankTransverse.V
